import Spiro.Boundaries
import Spiro.Exits
import Spiro.Synchronization

namespace Spiro

/-- Primes occurring with exact exponent one. -/
def singlePrimes (n : ℕ) := n.primeFactors.filter fun p => n.factorization p = 1

private theorem singles_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (singlePrimes (a*b)).card ≤ (singlePrimes a).card + (singlePrimes b).card := by
  apply le_trans (Finset.card_le_card ?_) (Finset.card_union_le (singlePrimes a) (singlePrimes b))
  intro p hp
  obtain ⟨mem,one⟩ := Finset.mem_filter.mp hp
  rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply] at one
  rw [Nat.primeFactors_mul ha.ne' hb.ne'] at mem
  have nz (n : ℕ) (h : n.factorization p = 1) : p ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  rcases (show a.factorization p = 1 ∨ b.factorization p = 1 by omega) with h | h
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨nz a h,h⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨nz b h,h⟩)

private theorem square_divisor_weight {n : ℕ} (pos : 0 < n) :
    ∃ v : ℕ, 0 < v ∧ v^2 ∣ n ∧ n.divisors.card ≤ 2^(singlePrimes n).card * (v^3).divisors.card := by
  obtain ⟨s,v,_,vp,eq,sf⟩ := Nat.sq_mul_squarefree_of_pos pos
  refine ⟨v,vp,⟨s,eq.symm⟩,?_⟩
  let factor := fun p : ℕ => if n.factorization p = 1 then 2 else 1
  have exp (p : ℕ) : n.factorization p = 2*v.factorization p+s.factorization p := by
    rw [← eq, Nat.factorization_mul (pow_ne_zero _ vp.ne') sf.ne_zero,Nat.factorization_pow]
    simp
  have loc (p : ℕ) : n.factorization p+1 ≤ factor p * ((v^3).factorization p+1) := by
    have h := exp p
    have small := sf.natFactorization_le_one p
    rw [Nat.factorization_pow]
    simp only [Finsupp.smul_apply,smul_eq_mul,factor]
    split <;> omega
  have sub : (v^3).primeFactors ⊆ n.primeFactors := by
    rw [Nat.primeFactors_pow _ (by decide : 3 ≠ 0),← eq,
      Nat.primeFactors_mul (pow_ne_zero _ vp.ne') sf.ne_zero,Nat.primeFactors_pow _ (by decide : 2 ≠ 0)]
    exact Finset.subset_union_left
  have extra (p : ℕ) (_ : p ∈ n.primeFactors) (out : p ∉ (v^3).primeFactors) :
      (v^3).factorization p + 1 = 1 := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff] at out
    simp_all
  calc
    _ = _ := Nat.card_divisors pos.ne'
    _ ≤ ∏ p ∈ n.primeFactors, factor p * ((v^3).factorization p+1) :=
      Finset.prod_le_prod' fun p _ => loc p
    _ = _ := by
      rw [Finset.prod_mul_distrib,← Finset.prod_subset sub extra,Nat.card_divisors (pow_ne_zero 3 vp.ne')]
      simp [factor,Finset.prod_ite,singlePrimes]

@[irreducible] private def C : ℕ := (18^(2^18))^3

private theorem bin_weight {v i : ℕ} (hi : v < 4^(i+1)) :
    (v^3).divisors.card^3 ≤ C*2^(i+1) := by
  have est := divisor_count_power_bound (v^3) 18 (by decide)
  have vl : v ≤ (2^(i+1))^2 := by
    apply Nat.le_of_lt
    rw [pow_right_comm, show 2^2=4 by decide]; exact hi
  have b := Nat.mul_le_mul_left ((18^(2^18))^18) (Nat.pow_le_pow_left vl 3)
  apply (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
  calc
    _ = (v^3).divisors.card^18 := by rw [← pow_mul]
    _ ≤ _ := est.trans b
    _ = _ := by simp only [C,mul_pow,← pow_mul,Nat.mul_assoc]

private theorem geometric_div (X J : ℕ) : (∑ i ∈ Finset.range J, X/2^i) ≤ 2*X := by
  induction J generalizing X with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero,Nat.div_one]
    have eq (i : ℕ) : X/2^(i+1) = (X/2)/2^i := by rw [Nat.div_div_eq_div_mul,pow_succ']
    simp_rw [eq]
    have := ih (X/2)
    omega

private theorem square_sum (X : ℕ) :
    ∑ v ∈ Finset.Icc 1 X, (v^3).divisors.card^3 * (X/v^2) ≤ 16*C*X := by
  let S := Finset.Icc 1 X
  let f := fun v : ℕ => (v^3).divisors.card^3 * (X/v^2)
  have maps (v : ℕ) (hv : v ∈ S) : Nat.log 4 v ∈ Finset.range (X+1) :=
    Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hv).2; have := Nat.log_le_self 4 v; omega)
  have bin (i : ℕ) : ∑ v ∈ S.filter (fun v => Nat.log 4 v = i), f v ≤ 8*C*(X/2^i) := by
    let V := S.filter (fun v => Nat.log 4 v = i)
    have bounds {v : ℕ} (hv : v ∈ V) : 4^i ≤ v ∧ v < 4^(i+1) := by
      obtain ⟨mem,rfl⟩ := Finset.mem_filter.mp hv
      exact ⟨Nat.pow_log_le_self 4 (Nat.ne_of_gt (Finset.mem_Icc.mp mem).1),
        Nat.lt_pow_succ_log_self (by decide) _⟩
    have sz : V.card ≤ 4^(i+1) := by
      have sub : V ⊆ Finset.range (4^(i+1)) := fun _ hv => Finset.mem_range.mpr (bounds hv).2
      simpa using Finset.card_le_card sub
    let A := 2^i
    have ap : 0 < A := by dsimp [A]; positivity
    have base : 4^i = A^2 := by dsimp [A]; rw [pow_right_comm]; rfl
    have step : A^3*(X/A^4) ≤ X/A := by
      apply (Nat.le_div_iff_mul_le ap).mpr
      calc
        _ = (X/A^4)*A^4 := by ring
        _ ≤ _ := Nat.div_mul_le_self _ _
    calc
      _ ≤ V.card • (C*2^(i+1)*(X/(4^i)^2)) := by
        apply Finset.sum_le_card_nsmul
        intro v hv
        exact Nat.mul_le_mul (bin_weight (bounds hv).2)
          (Nat.div_le_div_left (Nat.pow_le_pow_left (bounds hv).1 _) (by positivity))
      _ ≤ 4^(i+1) * (C*2^(i+1)*(X/(4^i)^2)) := Nat.mul_le_mul_right _ sz
      _ = 8*C*(A^3*(X/A^4)) := by
        rw [pow_succ 4,pow_succ 2,base,show (A^2)^2=A^4 by ring]
        change A^2*4*(C*(A*2)*(X/A^4)) = _
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ step
  calc
    _ = _ := (Finset.sum_fiberwise_of_maps_to maps f).symm
    _ ≤ ∑ i ∈ Finset.range (X+1), 8*C*(X/2^i) := Finset.sum_le_sum fun i _ => bin i
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have := Nat.mul_le_mul_left (8*C) (geometric_div X (X+1))
      simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using this

private theorem bounded_third_moment (S : Finset ℕ) {X k : ℕ}
    (ok : ∀ n ∈ S, n ∈ Finset.Icc 1 X ∧ (singlePrimes n).card ≤ k) :
    ∑ n ∈ S, n.divisors.card^3 ≤ (2^k)^3*(16*C*X) := by
  classical
  have ex (n : ℕ) : ∃ v : ℕ, 0 < n → 0 < v ∧ v^2 ∣ n ∧
      n.divisors.card ≤ 2^(singlePrimes n).card*(v^3).divisors.card := by
    by_cases pos : 0 < n
    · obtain ⟨v,h⟩ := square_divisor_weight pos
      exact ⟨v,fun _ => h⟩
    · exact ⟨0,fun h => False.elim (pos h)⟩
  choose v hv using ex
  have maps (n : ℕ) (hn : n ∈ S) : v n ∈ Finset.Icc 1 X := by
    obtain ⟨pos,le⟩ := Finset.mem_Icc.mp (ok n hn).1
    obtain ⟨vp,dvd,_⟩ := hv n pos
    have sqle := Nat.le_of_dvd pos dvd
    exact Finset.mem_Icc.mpr ⟨vp,by nlinarith⟩
  have fiber (b : ℕ) : ∑ n ∈ S.filter (fun n => v n = b), n.divisors.card^3 ≤
      (2^k)^3 * ((b^3).divisors.card^3 * (X/b^2)) := by
    let V := S.filter (fun n => v n = b)
    have sub : V ⊆ (Finset.range X.succ).filter (fun n => n ≠ 0 ∧ b^2 ∣ n) := by
      intro n hn
      obtain ⟨hin,eq⟩ := Finset.mem_filter.mp hn
      obtain ⟨pos,le⟩ := Finset.mem_Icc.mp (ok n hin).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,eq ▸ (hv n pos).2.1⟩
    have sz := Finset.card_le_card sub
    rw [Nat.card_multiples'] at sz
    calc
      _ ≤ V.card • (2^k*(b^3).divisors.card)^3 := by
        apply Finset.sum_le_card_nsmul
        intro n hn
        obtain ⟨hin,eq⟩ := Finset.mem_filter.mp hn
        have pos := (Finset.mem_Icc.mp (ok n hin).1).1
        apply Nat.pow_le_pow_left _ 3
        exact (eq ▸ (hv n pos).2.2).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (ok n hin).2))
      _ ≤ X/b^2*(2^k*(b^3).divisors.card)^3 := Nat.mul_le_mul_right _ sz
      _ = _ := by ring
  calc
    _ = _ := (Finset.sum_fiberwise_of_maps_to maps (fun n => n.divisors.card^3)).symm
    _ ≤ ∑ b ∈ Finset.Icc 1 X, (2^k)^3 * ((b^3).divisors.card^3 * (X/b^2)) :=
      Finset.sum_le_sum fun b _ => fiber b
    _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ (square_sum X)


private theorem bounded_products (S : Finset (ℕ × ℕ)) {X k : ℕ}
    (ok : ∀ z ∈ S, 0 < z.1 ∧ 0 < z.2 ∧ z.1*z.2 ≤ X ∧
      (singlePrimes z.1).card ≤ k ∧ (singlePrimes z.2).card ≤ k) :
    ∑ z ∈ S, z.1.divisors.card*z.2.divisors.card ≤ (2^(k+k))^3*(16*C*X) := by
  let prod := fun z : ℕ × ℕ => z.1*z.2
  let M := S.image prod
  have maps (z) (hz : z ∈ S) : prod z ∈ M := Finset.mem_image_of_mem _ hz
  have valid (m : ℕ) (hm : m ∈ M) : m ∈ Finset.Icc 1 X ∧ (singlePrimes m).card ≤ k+k := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨a,b,le,l,r⟩ := ok z hz
    exact ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos a b,le⟩,(singles_mul a b).trans (Nat.add_le_add l r)⟩
  have fiber (m : ℕ) (hm : m ∈ M) :
      ∑ z ∈ S.filter (fun z => prod z = m), z.1.divisors.card*z.2.divisors.card ≤ m.divisors.card^3 := by
    let V := S.filter (fun z => prod z = m)
    have mp : 0 < m := (Finset.mem_Icc.mp (valid m hm).1).1
    have dvd {z : ℕ × ℕ} (hz : z ∈ V) : z.1 ∣ m ∧ z.2 ∣ m := by
      obtain ⟨_,eq⟩ := Finset.mem_filter.mp hz
      change z.1*z.2 = m at eq
      exact ⟨⟨_,eq.symm⟩,⟨_,eq.symm.trans (Nat.mul_comm _ _)⟩⟩
    have sz : V.card ≤ m.divisors.card := by
      apply Finset.card_le_card_of_injOn Prod.fst (fun z hz => Nat.mem_divisors.mpr ⟨(dvd hz).1,mp.ne'⟩)
      rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd (eq : a = c)
      subst c
      have x : a*b = m := (Finset.mem_filter.mp hab).2
      have y : a*d = m := (Finset.mem_filter.mp hcd).2
      have pos := (ok _ (Finset.mem_filter.mp hab).1).1
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left pos (x.trans y.symm))
    calc
      _ ≤ V.card • (m.divisors.card*m.divisors.card) := by
        apply Finset.sum_le_card_nsmul
        intro z hz
        exact Nat.mul_le_mul (Finset.card_le_card (Nat.divisors_subset_of_dvd mp.ne' (dvd hz).1))
          (Finset.card_le_card (Nat.divisors_subset_of_dvd mp.ne' (dvd hz).2))
      _ ≤ m.divisors.card*(m.divisors.card*m.divisors.card) := Nat.mul_le_mul_right _ sz
      _ = _ := by ring
  calc
    _ = _ := (Finset.sum_fiberwise_of_maps_to maps (fun z => z.1.divisors.card*z.2.divisors.card)).symm
    _ ≤ ∑ m ∈ M, m.divisors.card^3 := Finset.sum_le_sum fiber
    _ ≤ _ := bounded_third_moment M valid

private def CanAdvance (P : ℕ → Prop) : Prop :=
  ∀ x, 0 < x → P x → ∃ y, x < y ∧ y ≤ h x ∧ P y

private theorem cross_bounded (P : ℕ → Prop) (adv : CanAdvance P) {a Q V : ℕ}
    (ap : 0 < a) (start : P a) (le : a ≤ Q) (qv : Q ≤ V) (cap : ∀ n < Q, h n ≤ V) :
    ∃ x, Q ≤ x ∧ x ≤ V ∧ P x := by
  generalize eq : Q-a = k
  induction k using Nat.strong_induction_on generalizing a with
  | h k ih =>
    by_cases done_ : Q ≤ a
    · exact ⟨a,done_,le.trans qv,start⟩
    obtain ⟨y,ay,yh,py⟩ := adv a ap start
    by_cases next : Q ≤ y
    · exact ⟨y,next,yh.trans (cap a (Nat.lt_of_not_ge done_)),py⟩
    · exact ih (Q-y) (by omega) (by omega) py (by omega) rfl

private theorem adjacent_advance : CanAdvance (fun n => ¬ Meets n (n+1)) := by
  intro n np bad
  obtain ⟨y,lo,hi,out⟩ := next_disjoint_adjacent np bad
  exact ⟨y,lo,hi.le,out⟩

/-- At any prescribed interval, only the jump at entry and the weights of
the unverified links inside the interval can pay for a disjoint boundary. -/
theorem interval_boundary_weight {d X H G : ℕ} (pos : 0 < d) (apart : ¬ Meets d (d+1))
    (before : d ≤ X) (cap : ∀ n < X, h n ≤ X+G) (F : Finset ℕ)
    (cert : ∀ n ∈ Finset.Ico X (X+H), n ∉ F → Meets n (n+1)) :
    H ≤ G + ∑ n ∈ Finset.Ico X (X+H) ∩ F, (n.divisors.card-1) := by
  obtain ⟨x,lo,hi,xb⟩ := cross_bounded _ adjacent_advance pos apart before (by omega) cap
  let P := fun n => X ≤ n ∧ ¬ Meets n (n+1)
  have adv (n : ℕ) (np : 0 < n) (p : P n) :
      ∃ y, n < y ∧ y ≤ n+(n.divisors.card-1) ∧ P y := by
    obtain ⟨y,ny,yh,by'⟩ := next_disjoint_adjacent np p.2
    change y < n+n.divisors.card at yh
    exact ⟨y,ny,by omega,p.1.trans ny.le,by'⟩
  have dist := distance_by_steps (P:=P) (fun n => n.divisors.card-1) adv F
    (show 0 < x by omega) (show P x from ⟨lo,xb⟩) (N:=X+H) (fun n _ lt p => by
      by_contra no
      exact p.2 (cert n (Finset.mem_Ico.mpr ⟨p.1,lt⟩) no))
  have sub : Finset.Ico x (X+H) ∩ F ⊆ Finset.Ico X (X+H) ∩ F := by
    intro n hn
    obtain ⟨hn,yes⟩ := Finset.mem_inter.mp hn
    obtain ⟨l,u⟩ := Finset.mem_Ico.mp hn
    exact Finset.mem_inter.mpr ⟨Finset.mem_Ico.mpr ⟨lo.trans l,u⟩,yes⟩
  have sum := Finset.sum_le_sum_of_subset (f:=fun n : ℕ => n.divisors.card-1) sub
  dsimp only at dist sum
  omega

/-- Any preselected interval with a small total weight of uncertified links
proves the prefix below its left endpoint, using a bound on the entering jump. -/
theorem coalescence_at_window {a b X H G : ℕ} (ap : 0 < a) (bp : 0 < b)
    (aX : a ≤ X) (bX : b ≤ X) (cap : ∀ n < X, h n ≤ X+G) (F : Finset ℕ)
    (cert : ∀ n ∈ Finset.Ico X (X+H), n ∉ F → Meets n (n+1))
    (light : G + ∑ n ∈ Finset.Ico X (X+H) ∩ F, (n.divisors.card-1) < H) : Meets a b := by
  let P := fun n => Meets n b
  have inv : Invariant P := fun n _ => meets_step n b
  have same (u v : ℕ) (pos : 0 < u) (uv : u ≤ v) (vX : v ≤ X) : P u ↔ P v := by
    by_contra no
    obtain ⟨d,lo,hi,changeAt⟩ := somewhere_changes uv no
    have bad : ¬ Meets d (d+1) := fun m => changeAt (link_label inv (by omega) (by omega) m)
    have contra := interval_boundary_weight (by omega) bad (by omega) cap F cert
    omega
  have eq : P a ↔ P b := by
    rcases le_total a b with h | h
    · exact same _ _ ap h bX
    · exact (same _ _ bp h aX).symm
  exact eq.mpr ⟨0,0,rfl⟩

private theorem shell_mass (P : ℕ → Prop) [DecidablePred P] (adv : CanAdvance P)
    {a Q : ℕ} (ap : 0 < a) (start : P a) (le : a ≤ Q) :
    2*Q ≤ ∑ n ∈ (Finset.Ico Q (4*Q)).filter P, n.divisors.card := by
  have cap (n : ℕ) (lt : n < Q) : h n ≤ 2*Q-1 := by
    have d := Nat.card_divisors_le_self n
    change n+n.divisors.card ≤ _
    omega
  obtain ⟨x,lo,hi,px⟩ := cross_bounded P adv ap start le (by omega) cap
  let F := (Finset.range (4*Q)).filter P
  have dist := distance_by_steps (P:=P) (fun n => n.divisors.card) adv F
    (by omega : 0 < x) px (N:=4*Q) (fun n _ lt ok => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,ok⟩)
  have sub : Finset.Ico x (4*Q) ∩ F ⊆ (Finset.Ico Q (4*Q)).filter P := by
    intro n hn
    obtain ⟨r,f⟩ := Finset.mem_inter.mp hn
    obtain ⟨l,u⟩ := Finset.mem_Ico.mp r
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,u⟩,(Finset.mem_filter.mp f).2⟩
  have sum := Finset.sum_le_sum_of_subset (f:=fun n : ℕ => n.divisors.card) sub
  dsimp only at dist sum
  omega

def fewSingles (k Q : ℕ) : Finset ℕ :=
  (Finset.Ico Q (4*Q)).filter (fun n => (singlePrimes n).card ≤ k)

/-- In every sufficiently long multiplicative interval there is a shell on
which the total jump weight of all numbers with few singleton primes is small.
The ratio depends only on k, not on the starting scale or the orbits. -/
theorem light_shells (k : ℕ) : ∃ R : ℕ, ∀ A : ℕ, 0 < A → ∃ Q : ℕ,
    A ≤ Q ∧ Q ≤ A*R ∧ (∑ n ∈ fewSingles k Q, n.divisors.card) < Q := by
  let K := (2^(k+k))^3*(16*C)
  let J := 16*K
  refine ⟨4^J,?_⟩
  intro A ap
  let q := fun i : ℕ => A*4^i
  let M := A^2*4^J
  let X := 16*M
  let S := fun i : ℕ => fewSingles k (q i) ×ˢ fewSingles k (q (J-i))
  let I := Finset.range (J+1)
  have paired (i : ℕ) (le : i ≤ J) : q i*q (J-i) = M := by
    dsimp [q,M]
    rw [show A*4^i*(A*4^(J-i)) = A^2*(4^i*4^(J-i)) by ring,← pow_add]
    rw [Nat.add_sub_of_le le]
  have valid (z : ℕ × ℕ) (hz : z ∈ I.biUnion S) : 0 < z.1 ∧ 0 < z.2 ∧ z.1*z.2 ≤ X ∧
      (singlePrimes z.1).card ≤ k ∧ (singlePrimes z.2).card ≤ k := by
    obtain ⟨i,hi,hz⟩ := Finset.mem_biUnion.mp hz
    have ile : i ≤ J := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    obtain ⟨z1,z2⟩ := Finset.mem_product.mp hz
    obtain ⟨r1,l1⟩ := Finset.mem_filter.mp z1
    obtain ⟨r2,l2⟩ := Finset.mem_filter.mp z2
    obtain ⟨lo1,up1⟩ := Finset.mem_Ico.mp r1
    obtain ⟨lo2,up2⟩ := Finset.mem_Ico.mp r2
    have qp (t : ℕ) : 0 < q t := Nat.mul_pos ap (by positivity)
    refine ⟨(qp i).trans_le lo1,(qp _).trans_le lo2,?_,l1,l2⟩
    calc
      _ ≤ 4*q i*(4*q (J-i)) := Nat.mul_le_mul up1.le up2.le
      _ = 16*(q i*q (J-i)) := by ring
      _ = _ := by rw [paired i ile]
  let w := fun z : ℕ × ℕ => z.1.divisors.card*z.2.divisors.card
  have sep {i j : ℕ} (lt : i < j) : Disjoint (S i) (S j) := by
    apply Finset.disjoint_left.mpr
    intro z zi zj
    have u := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_product.mp zi).1).1).2
    have l := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_product.mp zj).1).1).1
    have gap : 4*q i ≤ q j := by
      change 4*(A*4^i) ≤ A*4^j
      rw [show 4*(A*4^i) = A*4^(i+1) by rw [pow_succ]; ring]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) lt)
    omega
  have dis : (↑I : Set ℕ).PairwiseDisjoint S := by
    intro i _ j _ ne
    rcases lt_or_gt_of_ne ne with h | h
    · exact sep h
    · exact (sep h).symm
  by_contra no
  have heavy {i : ℕ} (hi : i ≤ J) : q i ≤ ∑ n ∈ fewSingles k (q i), n.divisors.card := by
    apply Nat.le_of_not_gt
    intro light
    exact no ⟨q i,Nat.le_mul_of_pos_right A (Nat.pow_pos (by decide)),
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi),light⟩
  have lower (i : ℕ) (hi : i ∈ I) : M ≤ ∑ z ∈ S i, w z := by
    have le := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [← paired i le]
    calc
      _ ≤ _ := Nat.mul_le_mul (heavy le) (heavy (Nat.sub_le _ _))
      _ = _ := by simp [S,w,Finset.sum_product,Finset.mul_sum,Finset.sum_mul]; rw [Finset.sum_comm]
  have upper := bounded_products (I.biUnion S) valid
  change (∑ z ∈ I.biUnion S, w z) ≤ _ at upper
  rw [Finset.sum_biUnion dis] at upper
  have contradiction := (Finset.sum_le_sum lower).trans upper
  simp only [I,Finset.sum_const,Finset.card_range,smul_eq_mul] at contradiction
  have id : (2^(k+k))^3*(16*C*X) = J*M := by dsimp [J,K,X]; ring
  rw [id,Nat.succ_mul] at contradiction
  have mp : 0 < M := by dsimp [M]; positivity
  omega

private theorem rich_shell (P : ℕ → Prop) (adv : CanAdvance P)
    {a Q k : ℕ} (ap : 0 < a) (pa : P a) (aQ : a ≤ Q)
    (light : (∑ n ∈ fewSingles k Q, n.divisors.card) < Q) :
    ∃ F ⊆ Finset.Ico Q (4*Q), (∀ n ∈ F, P n ∧ k < (singlePrimes n).card) ∧
      Q < ∑ n ∈ F, n.divisors.card ∧
      Q^2 ≤ F.card*((4*Q)*((4*Q).log2+1)^3) := by
  classical
  let S := (Finset.Ico Q (4*Q)).filter P
  let U := S ∩ fewSingles k Q
  let F := S \ U
  have sub : F ⊆ Finset.Ico Q (4*Q) := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have lowMass := (Finset.sum_le_sum_of_subset (f:=fun n : ℕ => n.divisors.card)
    (show U ⊆ fewSingles k Q from Finset.inter_subset_right)).trans_lt light
  have total := shell_mass P adv ap pa aQ
  have split := Finset.sum_sdiff (f:=fun n : ℕ => n.divisors.card) (show U ⊆ S from Finset.inter_subset_left)
  have mass : Q < ∑ n ∈ F, n.divisors.card := by
    change 2*Q ≤ ∑ n ∈ S, n.divisors.card at total
    change (∑ n ∈ F, n.divisors.card) + (∑ n ∈ U, n.divisors.card) = ∑ n ∈ S, n.divisors.card at split
    change (∑ n ∈ U, n.divisors.card) < Q at lowMass
    omega
  refine ⟨F,sub,?_,mass,?_⟩
  · intro n hn
    obtain ⟨hs,out⟩ := Finset.mem_sdiff.mp hn
    refine ⟨(Finset.mem_filter.mp hs).2,Nat.lt_of_not_ge (fun le => out ?_)⟩
    exact Finset.mem_inter.mpr ⟨hs,Finset.mem_filter.mpr ⟨sub hn,le⟩⟩
  · have cauchy := Finset.sum_mul_sq_le_sq_mul_sq (R:=ℕ) F (fun _ => 1) (fun n => n.divisors.card)
    simp only [one_mul,one_pow,Finset.sum_const,smul_eq_mul,mul_one] at cauchy
    have r : F ⊆ Finset.range (4*Q) := fun n m => Finset.mem_range.mpr (Finset.mem_Ico.mp (sub m)).2
    exact ((Nat.pow_le_pow_left mass.le 2).trans cauchy).trans
      (Nat.mul_le_mul_left _ ((Finset.sum_le_sum_of_subset r).trans (divisor_second_moment _)))

theorem rich_disjoint_adjacencies (k : ℕ) : ∃ R : ℕ, ∀ {d A : ℕ}, 0 < d →
    ¬ Meets d (d+1) → d ≤ A → ∃ Q, A ≤ Q ∧ Q ≤ A*R ∧
      ∃ F ⊆ Finset.Ico Q (4*Q), (∀ n ∈ F, ¬ Meets n (n+1) ∧ k < (singlePrimes n).card) ∧
        Q < ∑ n ∈ F, n.divisors.card ∧ Q^2 ≤ F.card*((4*Q)*((4*Q).log2+1)^3) := by
  obtain ⟨R,pick⟩ := light_shells k
  refine ⟨R,?_⟩
  intro d A pos apart le
  obtain ⟨Q,lo,hi,light⟩ := pick A (pos.trans_le le)
  exact ⟨Q,lo,hi,rich_shell _ adjacent_advance pos apart (le.trans lo) light⟩

theorem conjecture_iff_rich_links (k B : ℕ) : Conjecture ↔
    ∀ n > B, k < (singlePrimes n).card → Meets n (n+1) := by
  constructor
  · intro all n lt _
    exact all n (n+1) (by omega) (by omega)
  · intro links a b ap bp
    let P := fun n => Meets n b
    have inv : Invariant P := fun n _ => meets_step n b
    have same (x y : ℕ) (xp : 0 < x) (le : x ≤ y) : P x ↔ P y := by
      by_contra no
      obtain ⟨d,lo,_,changeAt⟩ := somewhere_changes le no
      have apart : ¬ Meets d (d+1) := fun m => changeAt (link_label inv (by omega) (by omega) m)
      obtain ⟨_,get⟩ := rich_disjoint_adjacencies k
      obtain ⟨Q,qlo,_,F,sub,good,mass,_⟩ := get (xp.trans_le lo) apart (le_max_left d (B+1))
      have nonempty : F.Nonempty := by
        by_contra empty
        rw [Finset.not_nonempty_iff_eq_empty.mp empty,Finset.sum_empty] at mass
        omega
      obtain ⟨n,hn⟩ := nonempty
      obtain ⟨bad,rich⟩ := good n hn
      have above := (Finset.mem_Ico.mp (sub hn)).1
      exact bad (links n (by omega) rich)
    have eq : P a ↔ P b := by
      rcases le_total a b with h | h
      · exact same _ _ ap h
      · exact (same _ _ bp h).symm
    exact eq.mpr ⟨0,0,rfl⟩

theorem orbit_many_single_primes {a : ℕ} (ap : 0 < a) (k B : ℕ) :
    ∃ i : ℕ, B < h^[i] a ∧ k < (singlePrimes (h^[i] a)).card := by
  let P := fun n => ∃ i : ℕ, h^[i] a = n
  have adv : CanAdvance P := by
    rintro n np ⟨i,rfl⟩
    exact ⟨_,step_gt np,le_rfl,i+1,Function.iterate_succ_apply' h i a⟩
  obtain ⟨_,pick⟩ := light_shells k
  obtain ⟨Q,lo,_,light⟩ := pick (max a (B+1)) (by omega)
  obtain ⟨F,sub,good,mass,_⟩ := rich_shell P adv ap ⟨0,rfl⟩ (by omega) light
  have nonempty : F.Nonempty := by
    by_contra empty
    rw [Finset.not_nonempty_iff_eq_empty.mp empty,Finset.sum_empty] at mass
    omega
  obtain ⟨n,hn⟩ := nonempty
  obtain ⟨⟨i,rfl⟩,rich⟩ := good n hn
  exact ⟨i,by have := (Finset.mem_Ico.mp (sub hn)).1; omega,rich⟩

theorem single_power_dvd_jump {n : ℕ} (pos : 0 < n) :
    2^(singlePrimes n).card ∣ n.divisors.card := by
  rw [Nat.card_divisors pos.ne']
  refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset _ _ (fun p => n.factorization p+1) (show singlePrimes n ⊆ n.primeFactors from Finset.filter_subset _ _))
  have loc (p : ℕ) (hp : p ∈ singlePrimes n) : 2 ∣ n.factorization p+1 := by
    rw [(Finset.mem_filter.mp hp).2]
  simpa using Finset.prod_dvd_prod_of_dvd (s:=singlePrimes n) (fun _ => 2) (fun p => n.factorization p+1) loc

theorem orbit_jump_divisible {a : ℕ} (ap : 0 < a) (k B : ℕ) :
    ∃ i : ℕ, B < h^[i] a ∧ 2^k ∣ (h^[i] a).divisors.card := by
  obtain ⟨i,hi,rich⟩ := orbit_many_single_primes ap k B
  exact ⟨i,hi,(Nat.pow_dvd_pow 2 rich.le).trans (single_power_dvd_jump (by omega))⟩

namespace CappedDivisors

/-- Single prime factors exceeding the cutoff. -/
def largeSingles (P n : ℕ) : Finset ℕ := (singlePrimes n).filter (P < ·)

/-- All large single prime factors together contribute at most one factor 2. -/
def jump (P n : ℕ) : ℕ := n.divisors.card / 2^((largeSingles P n).card-1)

private theorem counted_power {P n : ℕ} (pos : 0 < n) :
    2^(largeSingles P n).card ∣ n.divisors.card :=
  (Nat.pow_dvd_pow 2 (Finset.card_le_card (Finset.filter_subset _ _))).trans
    (single_power_dvd_jump pos)

theorem reconstruct {P n : ℕ} (pos : 0 < n) :
    2^((largeSingles P n).card-1) * jump P n = n.divisors.card :=
  Nat.mul_div_cancel' ((Nat.pow_dvd_pow 2 (Nat.sub_le _ 1)).trans (counted_power pos))

theorem jump_pos {P n : ℕ} (pos : 0 < n) : 0 < jump P n := by
  have original : 0 < n.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr pos.ne'⟩
  by_contra! zero
  rw [← reconstruct (P := P) pos, Nat.eq_zero_of_le_zero zero, Nat.mul_zero] at original
  exact (Nat.lt_irrefl 0) original

theorem odd_jump_iff_square {P n : ℕ} (pos : 0 < n) :
    Odd (jump P n) ↔ IsSquare n := by
  rw [← odd_divisor_count_iff_square pos]
  cases size : (largeSingles P n).card with
  | zero => simp [jump, size]
  | succ k =>
    obtain ⟨v,hv⟩ := counted_power (P := P) pos
    rw [size, pow_succ] at hv
    have eq := reconstruct (P := P) pos
    rw [size, Nat.succ_sub_one, hv, Nat.mul_assoc] at eq
    have capped := Nat.mul_left_cancel (show 0 < 2^k by positivity) eq
    have original : Even n.divisors.card := ⟨2^k*v, by rw [hv]; ring⟩
    have small : Even (jump P n) := ⟨v, by omega⟩
    exact iff_of_false (Nat.not_odd_iff_even.mpr small) (Nat.not_odd_iff_even.mpr original)

theorem jump_eq_of_square {P n : ℕ} (pos : 0 < n) (square : IsSquare n) :
    jump P n = n.divisors.card := by
  have odd := (odd_divisor_count_iff_square pos).mpr square
  cases size : (largeSingles P n).card with
  | zero => simp [jump, size]
  | succ k =>
    obtain ⟨v,hv⟩ := counted_power (P := P) pos
    rw [size, pow_succ] at hv
    have even : Even n.divisors.card := ⟨2^k*v, by rw [hv]; ring⟩
    exact (Nat.not_odd_iff_even.mpr even odd).elim

private theorem largeSingles_twice {P u : ℕ} (cut : 2 ≤ P) (up : 0 < u) :
    largeSingles P (2*u) = largeSingles P u := by
  ext p
  by_cases big : P < p
  · have ne : p ≠ 2 := by omega
    simp [largeSingles, singlePrimes, Nat.primeFactors_mul (by decide : 2 ≠ 0) up.ne',
      Nat.factorization_mul (by decide : 2 ≠ 0) up.ne', Nat.prime_two.primeFactors,
      Nat.prime_two.factorization, ne, Ne.symm ne, big]
  · simp [largeSingles, big]

theorem double_jump {P u : ℕ} (cut : 2 ≤ P) (odd : Odd u) :
    jump P (2*u) = 2*jump P u := by
  have count : (2*u).divisors.card = 2*u.divisors.card := by
    rw [odd.coprime_two_left.card_divisors_mul]; rfl
  simp only [jump, largeSingles_twice cut odd.pos, count]
  exact Nat.mul_div_assoc 2 ((Nat.pow_dvd_pow 2 (Nat.sub_le _ 1)).trans (counted_power odd.pos))

/-- The arithmetic cuts suffice for the concrete capped map at every cutoff. -/
theorem hits_of_cuts {P S y b D a : ℕ} (cut : 2 ≤ P) (c : StepCuts (jump P) S y b D)
    (pos : 0 < a) (start : a ≤ S) : ∃ i, (fun n => n+jump P n)^[i] a = 2*b :=
  c.hits jump_pos odd_jump_iff_square (fun odd => by rw [double_jump cut odd, Nat.mul_add]) pos start

theorem all_meet_of_cuts {P : ℕ} (cut : 2 ≤ P)
    (cuts : ∀ N, ∃ S y b D, N ≤ S ∧ StepCuts (jump P) S y b D)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ i j, (fun n => n+jump P n)^[i] a = (fun n => n+jump P n)^[j] b := by
  obtain ⟨S,y,u,D,reach,c⟩ := cuts (max a b)
  obtain ⟨i,hi⟩ := hits_of_cuts cut c ha ((le_max_left a b).trans reach)
  obtain ⟨j,hj⟩ := hits_of_cuts cut c hb ((le_max_right a b).trans reach)
  exact ⟨i,j,hi.trans hj.symm⟩

/-- On every fixed actual orbit the true jump exceeds the capped jump by
an arbitrarily large power of two, at arbitrarily high source positions. -/
theorem orbit_discrepancy {a : ℕ} (pos : 0 < a) (P k B : ℕ) :
    ∃ i, B < h^[i] a ∧ 2^k * jump P (h^[i] a) ≤ (h^[i] a).divisors.card := by
  obtain ⟨i,hi,rich⟩ := orbit_many_single_primes pos (P+k+2) B
  let n := h^[i] a
  have sub : largeSingles P n ⊆ singlePrimes n := Finset.filter_subset _ _
  have small : singlePrimes n \ largeSingles P n ⊆ Finset.range (P+1) := by
    intro p hp
    obtain ⟨mem, excluded⟩ := Finset.mem_sdiff.mp hp
    apply Finset.mem_range.mpr
    by_contra! large
    exact excluded (Finset.mem_filter.mpr ⟨mem, by omega⟩)
  have bound := Finset.card_le_card small
  rw [Finset.card_range] at bound
  have partition := Finset.card_sdiff_add_card_eq_card sub
  change P+k+2 < (singlePrimes n).card at rich
  have remaining : k ≤ (largeSingles P n).card-1 := by omega
  refine ⟨i, hi, ?_⟩
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) remaining)).trans
    (reconstruct (P := P) (n := n) (by dsimp [n]; omega)).le

end CappedDivisors

end Spiro
