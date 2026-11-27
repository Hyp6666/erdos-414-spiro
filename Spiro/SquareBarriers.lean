import Spiro

namespace Spiro.SquareBarriers

private def below (s : ℕ) (v : ℕ × ℕ) := (s+v.1)^2-v.2

private theorem double_count {u d Δ : ℕ} (lower : d < u^2) (inc : 0 < Δ)
    (multiple : (u^2-d)^2 ∣ Δ) :
    2*(u^2-d).divisors.card ≤ ((u+Δ)^2-d).divisors.card := by
  let x := u^2-d
  have eq : x+d = u^2 := Nat.sub_add_cancel lower.le
  have xpos : 0 < x := Nat.sub_pos_of_lt lower
  obtain ⟨k,hk⟩ := multiple
  change Δ = x^2*k at hk
  have kp : 0 < k := by cases k <;> simp_all
  let c := k*(2*u+Δ)
  have cp : 0 < c := Nat.mul_pos kp (by omega)
  have cop : x.Coprime (1+c*x) := (Nat.coprime_add_mul_right_right x 1 c).mpr x.coprime_one_right
  have factor : (u+Δ)^2-d = x*(1+c*x) := by
    apply Nat.sub_eq_of_eq_add
    dsimp [c]
    nlinarith only [eq,hk,congrArg (· * (2*u+Δ)) hk]
  have big : 1 < 1+c*x := by have := Nat.mul_pos cp xpos; omega
  have two : 1 < (1+c*x).divisors.card := Finset.one_lt_card.mpr
    ⟨1,Nat.one_mem_divisors.mpr (by omega),1+c*x,Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩,
      Nat.ne_of_lt big⟩
  rw [factor,cop.card_divisors_mul,mul_comm 2]
  exact Nat.mul_le_mul_left _ two

/-- Every prescribed progression of roots contains a subprogression along which
all the divisor counts at any finite family of offsets below squares exceed a
prescribed power of two. -/
theorem rich_subprogression (F : Finset (ℕ × ℕ)) (a q B e : ℕ) (hq : 0 < q) :
    ∃ b m : ℕ, 0 < m ∧ B < a+q*b ∧
      ∀ k : ℕ, ∀ v ∈ F, v.2 < (a+q*(b+m*k)+v.1)^2 ∧
        2^e ≤ (below (a+q*(b+m*k)) v).divisors.card := by
  induction e with
  | zero =>
    let b := B+1+∑ v ∈ F, v.2
    have bb : B < b := by dsimp [b]; omega
    have scale (n : ℕ) : n ≤ q*n := by simpa using Nat.mul_le_mul_right n hq
    refine ⟨b,1,by decide,by have := scale b; omega,?_⟩
    intro k v hv
    have small := Finset.single_le_sum (f:=fun v : ℕ × ℕ => v.2) (fun _ _ => Nat.zero_le _) hv
    have bound : v.2 < a+q*(b+1*k)+v.1 := by have := scale (b+1*k); dsimp [b] at *; omega
    have square : v.2 < (a+q*(b+1*k)+v.1)^2 := bound.trans_le (Nat.le_self_pow (by decide) _)
    exact ⟨square, Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr (Nat.sub_pos_of_lt square).ne'⟩⟩
  | succ e ih =>
    obtain ⟨b,m,hm,hb,old⟩ := ih
    let s := a+q*b
    let D := ∏ v ∈ F, (below s v)^2
    have old_at (v : ℕ × ℕ) (hv : v ∈ F) :
        v.2 < (s+v.1)^2 ∧ 2^e ≤ (below s v).divisors.card := by simpa [s] using old 0 v hv
    have Dpos : 0 < D := Finset.prod_pos fun v hv =>
      pow_pos (Nat.sub_pos_of_lt (old_at v hv).1) 2
    refine ⟨b+D,D,Dpos,by have := Nat.mul_pos hq Dpos; rw [Nat.mul_add]; omega,?_⟩
    intro k v hv
    let Δ := q*D*(k+1)
    have Δpos : 0 < Δ := Nat.mul_pos (Nat.mul_pos hq Dpos) (by omega)
    have mul : (below s v)^2 ∣ Δ := dvd_trans (Finset.dvd_prod_of_mem (fun w => (below s w)^2) hv)
      (show D ∣ Δ from ⟨q*(k+1),by dsimp [Δ]; ring⟩)
    have root : a+q*(b+D+D*k)+v.1 = (s+v.1)+Δ := by dsimp [s,Δ]; ring
    have lower := (old_at v hv).1
    have growth := double_count lower Δpos mul
    refine ⟨?_,?_⟩
    · rw [root]
      exact lower.trans_le (Nat.pow_le_pow_left (by omega) 2)
    · change 2^(e+1) ≤ ((a+q*(b+D+D*k)+v.1)^2-v.2).divisors.card
      rw [root,pow_succ,mul_comm _ 2]
      exact (Nat.mul_le_mul_left 2 (old_at v hv).2).trans growth

/-- A bounded final jump cannot reach any of the consecutive squares in these
blocks. Even the first W positions below each square jump beyond a margin J. -/
theorem overshoot_blocks (a q B K W J : ℕ) (hq : 0 < q) :
    ∃ b m : ℕ, 0 < m ∧ B < a+q*b ∧ ∀ k i d : ℕ, i < K → d ≤ W →
      let S := (a+q*(b+m*k)+i)^2
      d < S ∧ S+J < h (S-d) := by
  let F := (Finset.range K) ×ˢ (Finset.range (W+1))
  obtain ⟨b,m,hm,hb,rich⟩ := rich_subprogression F a q B (W+J+1) hq
  refine ⟨b,m,hm,hb,?_⟩
  intro k i d hi hd
  have mem : (i,d) ∈ F := Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi,Finset.mem_range.mpr (by omega)⟩
  obtain ⟨low,count⟩ := rich k (i,d) mem
  dsimp [below] at low count
  dsimp
  refine ⟨low,?_⟩
  have big := (W+J+1).lt_two_pow_self
  unfold h
  omega

/-- Solutions of the same positive Pell-type norm in one pair of residue
classes have multiplicatively separated first coordinates. No nonsquare
assumption on `w` is needed. -/
theorem norm_solution_spacing {u U v V w d : ℤ} (hu : 0 < u) (hv : 0 ≤ v)
    (hV : 0 ≤ V) (hw : 0 < w) (hd : 0 < d) (incr : u < U)
    (eq1 : u^2-w*v^2=d) (eq2 : U^2-w*V^2=d)
    (ru : U ≡ u [ZMOD d]) (rv : V ≡ v [ZMOD d]) : 2*u ≤ U := by
  let A := U*u-w*V*v
  let B := u*V-U*v
  have hU : 0 < U := hu.trans incr
  have ug : u^2 < U^2 := by nlinarith [mul_pos (sub_pos.mpr incr) (show 0 < U+u by omega)]
  have vg : v^2 < V^2 := by
    by_contra! rev
    linarith [mul_le_mul_of_nonneg_left rev hw.le]
  have cross : B * (u*V+U*v) = d*(V^2-v^2) := by
    dsimp [B]; linear_combination V^2 * eq1 - v^2 * eq2
  have hp : 0 < B*(u*V+U*v) := cross ▸ mul_pos hd (sub_pos.mpr vg)
  have bp : 0 < B := by
    apply lt_of_not_ge; intro bad
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg bad (add_nonneg (mul_nonneg hu.le hV) (mul_nonneg hU.le hv)))) hp
  have backward : A*U = d*u+w*B*V := by dsimp [A,B]; linear_combination u * eq2
  have ap : 0 < A := by
    apply lt_of_not_ge
    intro bad
    have nonpos := mul_nonpos_of_nonpos_of_nonneg bad (show 0 ≤ U by omega)
    linarith [backward,mul_pos hd hu,mul_nonneg (mul_nonneg hw.le bp.le) hV]
  have norm : A^2-w*B^2 = d^2 := by
    calc
      _ = (u^2-w*v^2)*(U^2-w*V^2) := by dsimp [A,B]; ring
      _ = _ := by rw [eq1,eq2]; ring
  have gt : d < A := by
    apply lt_of_not_ge
    intro bad
    nlinarith [mul_nonneg (sub_nonneg.mpr bad) (show 0 ≤ d+A by omega), mul_pos hw (sq_pos_of_pos bp)]
  have res : A ≡ d [ZMOD d] := by
    dsimp [A]
    convert (ru.mul_right u).sub (((rv.mul_left w).mul_right v)) using 1; nlinarith [eq1]
  have dvd := Int.modEq_zero_iff_dvd.mp (res.trans (Int.modEq_zero_iff_dvd.mpr (dvd_refl d)))
  obtain ⟨k,hk⟩ := dvd
  have k2 : 2 ≤ k := by
    apply le_of_not_gt
    intro small
    have le := mul_le_mul_of_nonneg_left (show k ≤ 1 by omega) hd.le
    nlinarith
  have high : 2*d ≤ A := by nlinarith [mul_le_mul_of_nonneg_left k2 hd.le]
  have forward : d*U = A*u+w*B*v := by dsimp [A,B]; linear_combination -U * eq1
  apply le_of_not_gt
  intro small
  nlinarith [mul_lt_mul_of_pos_left small hd, mul_le_mul_of_nonneg_right high hu.le,
    mul_nonneg (mul_nonneg hw.le bp.le) hv]

/-- If all the squares in a height interval are missing from the image, every
orbit started there at a nonsquare retains its initial parity through the interval. -/
theorem parity_through_missing_squares {l U a : ℕ} (ha : 0 < a) (start : l ≤ a)
    (ns : ¬ IsSquare a)
    (holes : ∀ x ∈ Finset.Icc l U, IsSquare x → ∀ n > 0, h n ≠ x) (j : ℕ)
    (below : h^[j] a ≤ U) : h^[j] a % 2 = a % 2 ∧ ¬ IsSquare (h^[j] a) := by
  induction j with
  | zero => exact ⟨rfl,ns⟩
  | succ j ih =>
    let n := h^[j] a
    have growth : a+j ≤ n := iterate_bound ha j
    have pos : 0 < n := by omega
    have inc := step_gt pos
    rw [Function.iterate_succ_apply'] at below ⊢
    change h n ≤ U at below
    obtain ⟨same,non⟩ := ih (show n ≤ U by omega)
    have ev := Nat.not_odd_iff_even.mp (fun odd => non ((odd_divisor_count_iff_square pos).mp odd))
    have zero := Nat.even_iff.mp ev
    refine ⟨?_,fun sq => holes (h n) (Finset.mem_Icc.mpr ⟨by omega,below⟩) sq n pos rfl⟩
    change (n+n.divisors.card)%2 = a%2
    change n%2 = a%2 at same
    omega

/-- Opposite-parity initial values have no asynchronous meeting below this cut. -/
theorem no_meeting_through_missing_squares {l U a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (sa : l ≤ a) (sb : l ≤ b) (na : ¬ IsSquare a) (nb : ¬ IsSquare b)
    (opp : a%2 ≠ b%2)
    (holes : ∀ x ∈ Finset.Icc l U, IsSquare x → ∀ n > 0, h n ≠ x)
    {i j : ℕ} (below : h^[i] a ≤ U) : h^[i] a ≠ h^[j] b := by
  intro hit
  have left := (parity_through_missing_squares ha sa na holes i below).1
  have right := (parity_through_missing_squares hb sb nb holes j (hit ▸ below)).1
  exact opp (left.symm.trans ((congrArg (· % 2) hit).trans right))

/-- One prescribed orbit needs a different long jump at each separated interval
which is missing from the one-step image. The indices occur in increasing order. -/
theorem jumps_across_missing_bands {a W D H : ℕ} (center : Fin H → ℕ) (pos : 0 < a)
    (start : ∀ i, a + W < center i)
    (jump : ∀ i n, n < center i → n.divisors.card ≤ D)
    (apart : ∀ i k, i < k → center i + D ≤ center k)
    (holes : ∀ i n, 0 < n → center i ≤ h n + W → center i + W < h n) :
    ∃ time : Fin H → ℕ, StrictMono time ∧ ∀ i,
      h^[time i] a + W < center i ∧ center i + W < h (h^[time i] a) ∧
      2 * W + 2 ≤ (h^[time i] a).divisors.card := by
  classical
  let x (j : ℕ) := h^[j] a
  have next (j : ℕ) : x (j+1) = h (x j) := Function.iterate_succ_apply' h j a
  have positive (j : ℕ) : 0 < x j := by
    have := iterate_bound pos j
    dsimp [x]
    omega
  have mono : StrictMono x := strictMono_nat_of_lt_succ fun j =>
    (step_gt (positive j)).trans_le (next j).ge
  have cross (i : Fin H) : ∃ j, x j + W < center i ∧ center i + W < h (x j) := by
    have ex : ∃ j, center i ≤ x j + W := ⟨center i, by
      have b := iterate_bound pos (center i)
      dsimp [x]
      omega⟩
    have reached := Nat.find_spec ex
    generalize e : Nat.find ex = j at reached
    cases j with
    | zero => exact False.elim (Nat.not_le_of_lt (start i) reached)
    | succ k =>
      refine ⟨k, Nat.lt_of_not_ge (Nat.find_min ex (by omega)), holes i _ (positive k) ?_⟩
      rwa [← next]
  choose time left right using cross
  refine ⟨time, ?_, ?_⟩
  · intro i k order
    apply Nat.lt_of_not_ge
    intro rev
    have hi := left i
    have cap := jump i (x (time i)) (by omega)
    have gap := apart i k order
    have far := right k
    have le := mono.monotone (Nat.succ_le_succ rev)
    rw [next, next] at le
    change x (time k) + (x (time k)).divisors.card ≤
      x (time i) + (x (time i)).divisors.card at le
    change center k + W < x (time k) + (x (time k)).divisors.card at far
    omega
  · intro i
    refine ⟨left i, right i, ?_⟩
    have lo := left i
    have hi := right i
    change center i + W < x (time i) + (x (time i)).divisors.card at hi
    change 2 * W + 2 ≤ (x (time i)).divisors.card
    omega

end Spiro.SquareBarriers
