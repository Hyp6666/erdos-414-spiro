import Spiro.Windows
import Spiro.Boundaries
import Spiro.Sparse
import Spiro.LocalRouting

namespace Spiro.Coloring

/-- A source in any prescribed invertible square class can send one actual
edge into any prescribed residue class, even with a different modulus. -/
theorem edge_from_square_class {q m u : ℕ} (hq : 0 < q) (hm : 0 < m)
    (unit : u.Coprime q) (B v : ℕ) :
    ∃ x > B, x ≡ u^2 [MOD q] ∧ h x ≡ v [MOD m] := by
  letI : NeZero q := ⟨hq.ne'⟩
  have ph := Nat.totient_pos.mpr hq
  let t := q.totient - 1
  obtain ⟨p,_,prime,eq⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    ((ZMod.isUnit_iff_coprime (u^t) q).mpr (unit.pow_left t)) 2
  have pu := (ZMod.natCast_eq_natCast_iff p (u^t) q).mp eq
  have inv : p*u ≡ 1 [MOD q] := by
    have step := pu.mul_right u
    rw [← pow_succ, show t+1=q.totient by dsimp [t]; omega] at step
    exact step.trans (Nat.ModEq.pow_totient unit)
  let E := 2*(q.totient*m-1)
  have mp := Nat.mul_pos ph hm
  have Eeq : E+2 = q.totient*(2*m) := by dsimp [E]; rw [show q.totient*(2*m)=2*(q.totient*m) by ring]; omega
  have pc : p.Coprime q := by
    apply (ZMod.isUnit_iff_coprime p q).mp
    rw [eq]
    exact (ZMod.isUnit_iff_coprime _ q).mpr (unit.pow_left _)
  have wrap : p^(E+2) ≡ 1 [MOD q] := by
    rw [Eeq, pow_mul]; simpa using (Nat.ModEq.pow_totient pc).pow (2*m)
  have source : p^E ≡ u^2 [MOD q] := by
    calc
      p^E ≡ p^E*(p*u)^2 [MOD q] := by simpa using (inv.pow 2).symm.mul_left (p^E)
      _ = p^(E+2)*u^2 := by ring
      _ ≡ u^2 [MOD q] := by simpa using wrap.mul_right (u^2)
  have cd : (p^E).divisors.card = E+1 := by simp [Nat.divisors_prime_pow prime]
  have md : m ∣ E+2 := ⟨q.totient*2, by rw [Eeq]; ring⟩
  have cop : (p^E).divisors.card.Coprime m := by
    rw [cd]
    apply Nat.Coprime.of_dvd_right md
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  obtain ⟨x,hx,same,dest⟩ := edge_from_unit_jump (pow_pos prime.pos _) hq hm cop B v
  exact ⟨x,hx,same.trans source,dest⟩

/-- Two actual monochromatic progressions must agree if the first one is an
invertible square class. Each progression may have its own modulus and cutoff. -/
theorem monochromatic_progressions_agree {α : Type*} {c : ℕ → α}
    (inv : ∀ n > 0, c (h n) = c n) {q m u v B : ℕ} (hq : 0 < q) (hm : 0 < m)
    (unit : u.Coprime q) {a b : α}
    (src : ∀ x > B, x ≡ u^2 [MOD q] → c x = a)
    (dst : ∀ y > B, y ≡ v [MOD m] → c y = b) : a = b := by
  obtain ⟨x,hx,ox,oy⟩ := edge_from_square_class hq hm unit B v
  have pos : 0 < x := by omega
  exact (src x hx ox).symm.trans ((inv x pos).symm.trans (dst _ (hx.trans (step_gt pos)) oy))

/-- A parity-dependent word on a window of one square-root length forces
agreement of every earlier pair of labels, through actual forward orbits. -/
theorem parity_window_forces_agreement {α : Type*} {c : ℕ → α}
    (inv : ∀ n > 0, c (h n) = c n) {s : ℕ} (large : 4096 ≤ s) (f : ℕ → α)
    (word : ∀ x ∈ Finset.Icc (s^2) (s^2+s), c x = f (x%2))
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (a0 : a ≤ s^2) (b0 : b ≤ s^2) : c a = c b := by
  have sqpos : 0 < s^2 := by positivity
  have small {n : ℕ} (hn : n ≤ s^2) : n.divisors.card ≤ s := by
    have cube := (divisor_count_cube_bound n).trans (Nat.mul_le_mul_left 4096 hn)
    have mul := Nat.mul_le_mul_right (s^2) large
    have le : n.divisors.card^3 ≤ s^3 := cube.trans (by simpa [pow_succ, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using mul)
    exact (Nat.pow_le_pow_iff_left (by decide : (3:ℕ) ≠ 0)).mp le
  have ends : ∀ n ≤ s^2, h n ≤ s^2+s := fun n hn => Nat.add_le_add hn (small hn)
  have inside : h (s^2) ∈ Finset.Icc (s^2) (s^2+s) := Finset.mem_Icc.mpr ⟨(step_gt sqpos).le, ends _ le_rfl⟩
  have base := word (s^2) (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)
  have same := (word _ inside).symm.trans ((inv _ sqpos).trans base)
  have odd := Nat.odd_iff.mp ((odd_divisor_count_iff_square sqpos).mpr ⟨s,by simp [pow_two]⟩)
  have both : f 0 = f 1 := by
    change f ((s^2+(s^2).divisors.card)%2) = f (s^2%2) at same
    rcases Nat.mod_two_eq_zero_or_one (s^2) with he | ho
    · rw [he,show (s^2+(s^2).divisors.card)%2=1 by omega] at same; exact same.symm
    · rw [ho,show (s^2+(s^2).divisors.card)%2=0 by omega] at same; exact same
  have const (n : ℕ) (hn : 0 < n) (before : n ≤ s^2) : c n = f 0 := by
    have visit : ∃ j : ℕ, h^[j] n ∈ Finset.Icc (s^2) (s^2+s) := by
      rcases before.lt_or_eq with lo | rfl
      · exact orbit_enters_window hn lo (fun v hv => ends v hv.le)
      · exact ⟨0,by simp⟩
    obtain ⟨j,hj⟩ := visit
    have eq : c (h^[j] n) = c n := by
      clear hj
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply',inv _ (by have := iterate_bound hn j; omega), ih]
    rw [← eq,word _ hj]
    rcases Nat.mod_two_eq_zero_or_one (h^[j] n) with he | ho
    · rw [he]
    · rw [ho]; exact both.symm
  exact (const a ha a0).trans (const b hb b0).symm

/-- No positive prime power below this level reaches it in a single step. -/
private def PrimePowerCut (t : ℕ) : Prop :=
  ∀ x, 0 < x → x < t → IsPrimePow x → h x < t

private theorem prime_cannot_cross {t x : ℕ} (large : 10 ≤ t) (res : t % 6 = 4)
    (prime : x.Prime) (before : x < t) : h x < t := by
  classical
  have card (e : ℕ) : (x^e).divisors.card = e+1 := by simp [Nat.divisors_prime_pow prime]
  have step : h x = x+2 := by simpa [h] using congrArg (x+·) (card 1)
  by_contra fail
  have crossed : t ≤ x+2 := by omega
  have cases : x = t-1 ∨ x = t-2 := by omega
  rcases cases with h | h
  · have dvd : 3 ∣ x := by omega
    rcases (Nat.dvd_prime prime).mp dvd with z | z <;> omega
  · have dvd : 2 ∣ x := by omega
    rcases (Nat.dvd_prime prime).mp dvd with z | z <;> omega

private theorem cut_finds_split {n t : ℕ} (above : 1 < n) (before : n < t)
    (cut : PrimePowerCut t) :
    ∃ i a b : ℕ, h^[i] n = a*b ∧ 1 < a ∧ 1 < b ∧ a.Coprime b ∧ a*b < t := by
  have cross : ∃ j : ℕ, t ≤ h^[j] n :=
    ⟨t, by have := iterate_bound (n:=n) (by omega) t; omega⟩
  have reached := Nat.find_spec cross
  generalize hj : Nat.find cross = j at reached
  cases j with
  | zero => exact (Nat.not_le_of_lt before reached).elim
  | succ i =>
    let z := h^[i] n
    have below : z < t := Nat.lt_of_not_ge (Nat.find_min cross (by omega : i < Nat.find cross))
    have zbig : 1 < z := by have := iterate_bound (n:=n) (by omega) i; dsimp [z]; omega
    rw [Function.iterate_succ_apply'] at reached
    have composite : ¬ IsPrimePow z := fun pp => (Nat.not_le_of_lt (cut z (by omega) below pp)) reached
    let p := z.minFac
    have prime : p.Prime := Nat.minFac_prime (by omega)
    let a := ordProj[p] z
    let b := ordCompl[p] z
    have product : a*b = z := Nat.ordProj_mul_ordCompl_eq_self _ _
    have epos := prime.factorization_pos_of_dvd (n:=z) (by omega) (Nat.minFac_dvd z)
    have abig : 1 < a := Nat.one_lt_pow epos.ne' prime.one_lt
    have bpos := Nat.ordCompl_pos p (show z ≠ 0 by omega)
    have bne : b ≠ 1 := by
      intro one
      apply composite
      exact (isPrimePow_nat_iff z).mpr ⟨p,z.factorization p,prime,epos,by simpa [one] using product⟩
    have cop : a.Coprime b := (Nat.coprime_ordCompl prime (show z ≠ 0 by omega)).pow_left _
    exact ⟨i,a,b,product.symm,abig,by change 0 < b at bpos; omega,cop,product ▸ below⟩

private theorem cut_room {k : ℕ} (hk : 16 ≤ k) : 21*(2*k+4)^2+7 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith [Nat.zero_le (k*k)]

/-- In each large dyadic interval some level is unreachable in one step from
any smaller prime power. The finite forbidden set also permits composite bases. -/
private theorem large_prime_power_cut {n : ℕ} (large : 4^16 ≤ n) :
    ∃ t, n < t ∧ t ≤ 2*n ∧ PrimePowerCut t := by
  classical
  let k := Nat.log 4 n
  let A := 2^k
  let B := 3*A
  let E := 2*k+3
  let D := 2*k+4
  have np : 0 < n := by omega
  have kp : 16 ≤ k := Nat.le_log_of_pow_le (by decide) large
  have ap : 0 < A := by dsimp [A]; positivity
  have four : 4^k = A^2 := by dsimp [A]; rw [pow_right_comm]; rfl
  have low : A^2 ≤ n := four ▸ Nat.pow_log_le_self 4 np.ne'
  have top : n < A^2*4 := calc
    n < 4^(k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 4) n
    _ = _ := by rw [pow_succ 4 k,four]
  have room : 21*D^2+7 ≤ A := cut_room kp
  have budget : B*E*D < n/7 := by
    apply Nat.lt_of_succ_le
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 7)).mpr
    have eh : E+1=D := rfl
    dsimp only [B]
    nlinarith [Nat.mul_le_mul_right A room, Nat.zero_le (A*D)]
  let triples := (Finset.range B) ×ˢ ((Finset.range E) ×ˢ (Finset.range D))
  let bad := triples.image (fun z => z.1^z.2.1+z.2.2)
  let c := fun i => 6*(n/6+1+i)+4
  let candidates := (Finset.range (n/7)).image c
  have bc : bad.card ≤ B*E*D := by
    exact Finset.card_image_le.trans (by simp [triples, Nat.mul_assoc])
  have cc : candidates.card = n/7 := by
    rw [Finset.card_image_of_injective _ (show Function.Injective c by
      intro i j eq; dsimp [c] at eq; omega)]
    simp
  obtain ⟨t,mem,good⟩ := Finset.exists_mem_not_mem_of_card_lt_card
    (s:=bad) (t:=candidates) (by omega)
  obtain ⟨i,ir,eq⟩ := Finset.mem_image.mp mem
  have ib := Finset.mem_range.mp ir
  change 6*(n/6+1+i)+4=t at eq
  have before : n<t := by omega
  have atmost : t≤2*n := by omega
  refine ⟨t,before,atmost,?_⟩
  intro x xp xt pp
  obtain ⟨p,e,prime,ep,rfl⟩ := (isPrimePow_nat_iff x).mp pp
  by_cases one : e=1
  · subst e
    simp only [pow_one] at xt ⊢
    exact prime_cannot_cross (by omega) (by omega) prime xt
  have sq : p^2 ≤ p^e := Nat.pow_le_pow_right prime.pos (by omega)
  have pb : p < B := by dsimp [B]; nlinarith
  have bound : 2^e < 2^(2*k+3) := by
    have base := Nat.pow_le_pow_left prime.two_le e
    rw [pow_add, show 2^(2*k)=A^2 by dsimp [A]; rw [Nat.mul_comm 2 k,pow_mul]]
    norm_num
    nlinarith
  have eb : e < E := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp bound
  have card : (p^e).divisors.card = e+1 := by simp [Nat.divisors_prime_pow prime]
  apply Nat.lt_of_not_ge
  intro crossed
  have span : t ≤ p^e+(e+1) := by simpa [h,card] using crossed
  have dd : t-p^e < D := by dsimp [E] at eb; dsimp [D]; omega
  apply good
  exact Finset.mem_image.mpr ⟨(p,e,t-p^e),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr pb,Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr eb,Finset.mem_range.mpr dd⟩⟩,by dsimp; omega⟩

/-- A candidate for the largest integer whose `e`th power is below `t`.
The certificate verifies both bounding powers separately. -/
private def rootGuess (t e : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    let mid := (lo+hi)/2
    if mid^e < t then rootGuess t e fuel mid hi else rootGuess t e fuel lo mid

private def checkedCut (t : ℕ) : Bool :=
  decide (10 ≤ t ∧ t % 6 = 4 ∧ t ≤ 2^34) &&
    (List.range 34).all (fun e =>
      let b := rootGuess t e 34 0 t
      decide (e<2 ∨ t≤2^e ∨ b^e+e+1<t ∧ t≤(b+1)^e))

private theorem checkedCut_sound {t : ℕ} (ok : checkedCut t = true) : PrimePowerCut t := by
  obtain ⟨info,check⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨large,res,top⟩ := of_decide_eq_true info
  intro x _ before pp
  obtain ⟨p,e,prime,ep,rfl⟩ := (isPrimePow_nat_iff x).mp pp
  by_cases one : e=1
  · subst e
    simp only [pow_one] at before ⊢
    exact prime_cannot_cross large res prime before
  have epow : 2^e < 2^34 := (Nat.pow_le_pow_left prime.two_le e).trans_lt (before.trans_le top)
  have small := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp epow
  have val := of_decide_eq_true (List.all_eq_true.mp check e (List.mem_range.mpr small))
  let b := rootGuess t e 34 0 t
  change e<2 ∨ t≤2^e ∨ b^e+e+1<t ∧ t≤(b+1)^e at val
  rcases val with low | high | ⟨left,right⟩
  · omega
  · exact (Nat.not_le_of_lt before (high.trans (Nat.pow_le_pow_left prime.two_le e))).elim
  · have pb : p ≤ b := by
      apply Nat.le_of_not_gt
      intro gt
      exact (Nat.not_le_of_lt before) (right.trans (Nat.pow_le_pow_left gt e))
    have card : (p^e).divisors.card = e+1 := by simp [Nat.divisors_prime_pow prime]
    have := Nat.pow_le_pow_left pb e
    simp only [h,card]
    omega

private def checkedChain (cap prev : ℕ) : List ℕ → Bool
  | [] => decide (cap ≤ prev)
  | t::ts => decide (prev<t ∧ t≤2*prev) && checkedCut t && checkedChain cap t ts

private theorem checkedChain_sound {cap n : ℕ} (below : n < cap) (ts : List ℕ) :
    ∀ prev ≤ n, checkedChain cap prev ts = true → ∃ t, n<t ∧ t≤2*n ∧ PrimePowerCut t := by
  induction ts with
  | nil =>
    intro prev le check
    exact (Nat.not_le_of_lt below ((of_decide_eq_true check).trans le)).elim
  | cons t ts ih =>
    intro prev le check
    obtain ⟨both,tail⟩ := Bool.and_eq_true_iff.mp check
    obtain ⟨order,cut⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨_,size⟩ := of_decide_eq_true order
    rcases lt_or_ge n t with before | after
    · exact ⟨t,before,by omega,checkedCut_sound cut⟩
    · exact ih _ after tail

private def smallCuts : List ℕ :=
  [16,22,40,76,148,286,568,1132,2260,4516,9022,18040,36076,72148,
   144292,288580,577156,1154308,2308612,4617220,9234436,18468868,
   36937732,73875460,147750916,295501828,591003652,1182007300,
   2364014596,4728029188]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem smallCuts_ok : checkedChain (4^16) 8 smallCuts = true := by decide

private theorem orbit_coprime_factor_descent_from_eight {n : ℕ} (above : 8 ≤ n) :
    ∃ i a b : ℕ, h^[i] n = a*b ∧ 1<a ∧ a<n ∧ 1<b ∧ b<n ∧ a.Coprime b ∧ a*b<2*n := by
  have cuts : ∃ t, n<t ∧ t≤2*n ∧ PrimePowerCut t := by
    rcases lt_or_ge n (4^16) with low | high
    · exact checkedChain_sound low smallCuts 8 above smallCuts_ok
    · exact large_prime_power_cut high
  obtain ⟨t,before,upper,cut⟩ := cuts
  obtain ⟨i,a,b,hit,ab,bb,cop,bound⟩ := cut_finds_split (by omega) before cut
  exact ⟨i,a,b,hit,ab,by nlinarith,bb,by nlinarith,cop,by omega⟩

/-- A real orbit started at `n ≥ 6` contains a product of two coprime proper
factors below `2*n`; both factors are strictly smaller than the start. -/
theorem orbit_coprime_factor_descent {n : ℕ} (above : 6 ≤ n) :
    ∃ i a b : ℕ, h^[i] n = a*b ∧ 1<a ∧ a<n ∧ 1<b ∧ b<n ∧ a.Coprime b ∧ a*b<2*n := by
  rcases lt_or_ge n 8 with small | large
  · interval_cases n
    · exact ⟨0,2,3,by decide⟩
    · exact ⟨2,3,4,by decide⟩
  · exact orbit_coprime_factor_descent_from_eight large

private theorem first_seven_meet {n : ℕ} (hn : 0<n) (small : n<8) : Meets n 1 := by
  interval_cases n
  · exact ⟨0,0, rfl⟩
  · exact ⟨0,1, by decide⟩
  · exact ⟨2,3, by decide⟩
  · exact ⟨0,2, by decide⟩
  · exact ⟨1,3, by decide⟩
  · exact ⟨3,6, by decide⟩
  · exact ⟨0,3, by decide⟩

/-- An orbit-invariant property containing 1 and closed under coprime
products holds on every positive integer. -/
theorem invariant_of_coprime_products {P : ℕ → Prop} (inv : Invariant P) (one : P 1)
    (mul : ∀ a b : ℕ, 1<a → 1<b → a.Coprime b → P a → P b → P (a*b)) :
    ∀ n : ℕ, 0<n → P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases lt_or_ge n 8 with small | large
    · obtain ⟨i,j,eq⟩ := first_seven_meet hn small
      exact (iterate_invariant inv hn i).mp (eq ▸ (iterate_invariant inv (by decide : 0<1) j).mpr one)
    · obtain ⟨i,a,b,eq,ap,al,bp,bl,cop,_⟩ := orbit_coprime_factor_descent_from_eight large
      exact (iterate_invariant inv hn i).mp
        (eq ▸ mul a b ap bp cop (ih a al (by omega)) (ih b bl (by omega)))

/-- Ordinary multiplicativity on coprime pairs suffices here, in any monoid. -/
theorem multiplicative_invariant_constant {M : Type*} [Monoid M] {f : ℕ → M}
    (inv : ∀ n>0, f (h n)=f n) (one : f 1=1)
    (mul : ∀ a b : ℕ, a.Coprime b → f (a*b)=f a*f b) :
    ∀ n>0, f n=1 := by
  apply invariant_of_coprime_products (P:=fun n => f n=1) (fun n hp => by
    change f (h n)=1 ↔ f n=1; rw [inv n hp]) one
  intro a b _ _ cop av bv
  rw [mul a b cop,av,bv,one_mul]

/-- If the branch containing 1 is closed under coprime multiplication,
it already contains every branch. -/
theorem conjecture_iff_coprime_product_closure : Conjecture ↔
    ∀ a b : ℕ, 1<a → 1<b → a.Coprime b → Meets a 1 → Meets b 1 → Meets (a*b) 1 := by
  constructor
  · intro all a b ap bp _ _ _
    exact all _ _ (Nat.mul_pos (by omega) (by omega)) (by decide)
  · intro closed
    have all := invariant_of_coprime_products (P:=fun n => Meets n 1)
      (fun n _ => meets_step n 1) ⟨0,0,rfl⟩ closed
    apply conjecture_iff_invariants.mpr
    intro P inv a b ap bp
    exact (link_label inv ap (by decide) (all a ap)).trans
      (link_label inv bp (by decide) (all b bp)).symm

private theorem somewhere_changes_by_two {P : ℕ → Prop} (x k : ℕ)
    (diff : ¬ (P x ↔ P (x+2*k))) :
    ∃ j < k, ¬ (P (x+2*j) ↔ P (x+2*(j+1))) := by
  by_contra! same
  apply diff
  have chain (j : ℕ) (le : j ≤ k) : P x ↔ P (x+2*j) := by
    induction j with
    | zero => simp
    | succ j ih => exact (ih (by omega)).trans (same j (by omega))
  exact chain k le_rfl

/-- Across a nonsquare odd source, a boundary between two consecutive odd
vertices forces a later such boundary before the source finishes its step. -/
theorem next_disjoint_odd_pair {n : ℕ} (source : Odd n) (dest : Odd (h n))
    (apart : ¬ Meets n (n+2)) :
    ∃ d : ℕ, n+2 ≤ d ∧ d+2 ≤ h n ∧ Odd d ∧ ¬ Meets d (d+2) := by
  let P := fun x => Meets x n
  have inv : Invariant P := fun x _ => meets_step x n
  have here : P (h n) := (inv n source.pos).mpr ⟨0,0,rfl⟩
  have there : ¬P (n+2) := by
    rintro ⟨i,j,same⟩
    exact apart ⟨j,i,same.symm⟩
  have inc := step_gt source.pos
  obtain ⟨a,ha⟩ := source
  obtain ⟨b,hb⟩ := dest
  have atEnd : n+2+2*(b-(a+1)) = h n := by omega
  obtain ⟨j,hj,change⟩ := somewhere_changes_by_two (P:=P) (n+2) (b-(a+1))
    (by rw [atEnd]; exact fun e => there (e.mpr here))
  refine ⟨n+2+2*j,by omega,by omega,⟨a+1+j,by omega⟩,?_⟩
  intro meet
  apply change
  rw [show n+2+2*(j+1) = (n+2+2*j)+2 by omega]
  exact link_label inv (by omega) (by omega) meet

private theorem double_iterate_before_cut {a S : ℕ} (odd : Odd a)
    (preserve : ∀ x, a ≤ x → x < S → Odd x → Odd (h x))
    (i : ℕ) (below : h^[i] (2*a) ≤ 2*S) :
    h^[i] (2*a) = 2*h^[i] a ∧ Odd (h^[i] a) := by
  induction i with
  | zero => exact ⟨rfl,odd⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at below
    have grow := iterate_bound (n:=2*a) (by have := odd.pos; omega) i
    have inc := step_gt (n:=h^[i] (2*a)) (by have := odd.pos; omega)
    obtain ⟨eq,od⟩ := ih (by omega)
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',eq,double_step od]
    exact ⟨rfl,preserve _ (by have := iterate_bound odd.pos i; omega) (by omega) od⟩

/-- Two disjoint odd paths cannot have even a transient intersection of
their doubles at or before twice a common parity-preserving cutoff. -/
theorem doubled_meeting_above_cut {a b S : ℕ} (oa : Odd a) (ob : Odd b)
    (pa : ∀ x, a ≤ x → x < S → Odd x → Odd (h x))
    (pb : ∀ x, b ≤ x → x < S → Odd x → Odd (h x))
    (apart : ¬ Meets a b) {i j : ℕ}
    (equal : h^[i] (2*a) = h^[j] (2*b)) : 2*S < h^[i] (2*a) := by
  by_contra! below
  have ea := (double_iterate_before_cut oa pa i below).1
  have eb := (double_iterate_before_cut ob pb j (equal ▸ below)).1
  exact apart ⟨i,j,by omega⟩

section ProductGrid

open Finset
open scoped BigOperators

/-- On one forward orbit, discarding all length-r segments that visit an
exceptional vertex removes at most r times the number of such vertices. -/
theorem orbit_window_exclusions {a : ℕ} (pos : 0<a)
    (starts exceptional : Finset ℕ) (r : ℕ) :
    ((range r).biUnion (fun j => starts.filter (fun i => h^[i+j] a ∈ exceptional))).card
      ≤ r*exceptional.card := by
  have inc : StrictMono (fun i => h^[i] a) := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [Function.iterate_succ_apply']
    exact step_gt (by have := iterate_bound pos i; omega)
  have bound (j : ℕ) (_ : j ∈ range r) :
      (starts.filter (fun i => h^[i+j] a ∈ exceptional)).card ≤ exceptional.card :=
    Finset.card_le_card_of_injOn (fun i => h^[i+j] a)
      (fun _ hi => (Finset.mem_filter.mp hi).2)
      (fun i _ k _ eq => by have := inc.injective eq; omega)
  simpa only [Finset.card_range] using Finset.card_biUnion_le_card_mul (range r)
    (fun j => starts.filter (fun i => h^[i+j] a ∈ exceptional)) exceptional.card bound

/-- An equal sequence of actual divisor counts preserves the difference of
the starting positions throughout the two orbit segments. -/
theorem parallel_iterates_of_same_steps {x y r : ℕ}
    (same : ∀ i < r, (h^[i] x).divisors.card = (h^[i] y).divisors.card)
    {j : ℕ} (le : j ≤ r) : h^[j] x + y = h^[j] y + x := by
  induction j with
  | zero => exact Nat.add_comm x y
  | succ j ih =>
    have prev := ih (by omega)
    have next := same j (by omega)
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change h^[j] x + (h^[j] x).divisors.card + y =
      h^[j] y + (h^[j] y).divisors.card + x
    omega

/-- Count the possible left subsets at each right vertex. Enough incidences
give a set of k left vertices with at least k common right neighbors. -/
theorem common_neighbors_of_binomial_mass {α β : Type*} [DecidableEq α]
    (left : Finset α) (right : Finset β) (neighbors : β → Finset α)
    (inside : ∀ b ∈ right, neighbors b ⊆ left) (k : ℕ)
    (mass : left.card.choose k * (k-1) <
      ∑ b ∈ right, (neighbors b).card.choose k) :
    ∃ A ∈ left.powersetCard k, k ≤ (right.filter fun b => A ⊆ neighbors b).card := by
  classical
  have subsets (b : β) (hb : b ∈ right) :
      ((left.powersetCard k).filter fun A => A ⊆ neighbors b) =
        (neighbors b).powersetCard k := by
    ext A
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans (inside b hb),h.2⟩,h.1⟩⟩
  have count :
      ∑ A ∈ left.powersetCard k, (right.filter fun b => A ⊆ neighbors b).card =
        ∑ b ∈ right, (neighbors b).card.choose k := by
    calc
      _ = ∑ A ∈ left.powersetCard k, ∑ b ∈ right,
            (if A ⊆ neighbors b then 1 else 0 : ℕ) := by simp
      _ = ∑ b ∈ right, ∑ A ∈ left.powersetCard k,
            (if A ⊆ neighbors b then 1 else 0 : ℕ) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [Finset.sum_boole, Nat.cast_id, subsets b hb, Finset.card_powersetCard]
  by_contra! fail
  have upper := Finset.sum_le_sum (s:=left.powersetCard k)
    (g:=fun _ => k-1) (fun A hA => Nat.le_sub_one_of_lt (fail A hA))
  rw [count] at upper
  apply not_lt_of_ge upper
  simpa [Finset.card_powersetCard] using mass

end ProductGrid

end Spiro.Coloring
