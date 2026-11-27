import Spiro

namespace Spiro

private theorem exponent_cube (e : ℕ) : (e + 1)^3 ≤ 8 * 2^e := by
  induction e with
  | zero => decide
  | succ e ih =>
    by_cases small : e < 3
    · interval_cases e <;> decide
    · have hx : ∃ k, e = k + 3 := ⟨e-3, by omega⟩
      obtain ⟨k, rfl⟩ := hx
      calc
        _ ≤ 2 * (k+3+1)^3 := by ring_nf; omega
        _ ≤ 2 * (8 * 2^(k+3)) := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [pow_succ]; ring

/-- An explicit elementary form of the divisor bound valid for every exponent. -/
theorem divisor_count_power_bound (n d : ℕ) (hd : 0 < d) :
    n.divisors.card ^ d ≤ (d^(2^d))^d * n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [hd.ne']
  let c := fun p : ℕ => if p < 2^d then d^d else 1
  have localBound (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p+1)^d ≤ c p * p^(n.factorization p) := by
    let e := n.factorization p
    have prime := Nat.prime_of_mem_primeFactors hp
    by_cases small : p < 2^d
    · simp only [c, if_pos small]
      have dq := Nat.div_add_mod e d
      have rem := Nat.mod_lt e hd
      have size : e+1 ≤ d*(e/d+1) := by rw [Nat.mul_add]; omega
      have powBound := Nat.mul_le_mul_left d (show e/d+1 ≤ 2^(e/d) from (e/d).lt_two_pow_self)
      calc
        _ ≤ (d*2^(e/d))^d := Nat.pow_le_pow_left (size.trans powBound) _
        _ = d^d * 2^(d*(e/d)) := by rw [mul_pow, ← pow_mul, Nat.mul_comm (e/d) d]
        _ ≤ d^d * 2^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left prime.two_le e)
    · simp only [c, if_neg small, one_mul]
      calc
        _ ≤ (2^e)^d := Nat.pow_le_pow_left e.lt_two_pow_self d
        _ = (2^d)^e := pow_right_comm _ _ _
        _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have sub : (n.primeFactors.filter (· < 2^d)) ⊆ Finset.range (2^d) :=
    fun _ hm => Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
  have cost : n.primeFactors.prod c ≤ (d^(2^d))^d := by
    simp only [c, Finset.prod_ite, Finset.prod_const, one_pow, Nat.mul_one]
    rw [pow_right_comm d (2^d) d]
    exact Nat.pow_le_pow_right (Nat.pow_pos hd) (by simpa using Finset.card_le_card sub)
  calc
    _ = ∏ p ∈ n.primeFactors, (n.factorization p+1)^d := by
      rw [Nat.card_divisors hn.ne', Finset.prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors, c p * p^(n.factorization p) := Finset.prod_le_prod' localBound
    _ = n.primeFactors.prod c * n := by
      rw [Finset.prod_mul_distrib]
      exact congrArg (_ * ·) (Nat.factorization_prod_pow_eq_self hn.ne')
    _ ≤ _ := Nat.mul_le_mul_right n cost

/-- An elementary uniform sub-square-root bound for the jump length. -/
theorem divisor_count_cube_bound (n : ℕ) : n.divisors.card ^ 3 ≤ 4096 * n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · decide
  let c (p : ℕ) := if p < 8 then 8 else 1
  have localBound (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p + 1)^3 ≤ c p * p^(n.factorization p) := by
    have prime := Nat.prime_of_mem_primeFactors hp
    by_cases small : p < 8
    · simp [c, small]
      exact (exponent_cube _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left prime.two_le _))
    · simp [c, small]
      let e := n.factorization p
      have elementary (k : ℕ) : k + 1 ≤ 2^k := by
        induction k with
        | zero => decide
        | succ k ih => rw [pow_succ]; omega
      calc
        (e+1)^3 ≤ (2^e)^3 := Nat.pow_le_pow_left (elementary e) _
        _ = 8^e := by rw [← pow_mul, Nat.mul_comm e, pow_mul]; norm_num
        _ ≤ p^e := Nat.pow_le_pow_left (by omega) _
  have sub : (n.primeFactors.filter (· < 8)) ⊆ ({2,3,5,7} : Finset ℕ) := by
    intro p hp
    obtain ⟨mem, lt⟩ := Finset.mem_filter.mp hp
    have prime := Nat.prime_of_mem_primeFactors mem
    have classify : ∀ v : Fin 8, Nat.Prime v.val → v.val ∈ ({2,3,5,7} : Finset ℕ) := by decide
    exact classify ⟨p, lt⟩ prime
  have cost : n.primeFactors.prod c ≤ 4096 := by
    simp only [c, Finset.prod_ite, Finset.prod_const, one_pow, Nat.mul_one]
    have sz := Finset.card_le_card sub
    have four : ({2,3,5,7} : Finset ℕ).card = 4 := by decide
    rw [four] at sz
    exact Nat.pow_le_pow_right (by decide : 0 < 8) sz
  calc
    _ = ∏ p ∈ n.primeFactors, (n.factorization p + 1)^3 := by rw [Nat.card_divisors hn.ne', Finset.prod_pow]
    _ ≤ _ := Finset.prod_le_prod' localBound
    _ = (n.primeFactors.prod c) * n := by
      rw [Finset.prod_mul_distrib]
      exact congrArg (_ * ·) (Nat.factorization_prod_pow_eq_self hn.ne')
    _ ≤ _ := Nat.mul_le_mul_right n cost

/-- A finite list of square classes cannot contain a whole infinite orbit.
The prime(s) occurring to odd multiplicity cannot all come from a fixed finite list. -/
theorem leaves_finite_square_classes (D : Finset ℕ) {a : ℕ} (ha : 0 < a) :
    ∃ i : ℕ, ∀ d ∈ D, ∀ m : ℕ, h^[i] a ≠ d * m^2 := by
  classical
  let t := a + 16 * D.card + 1
  let N := t^6
  let candidates := (D ×ˢ Finset.range (t^3)).image (fun dm : ℕ × ℕ => dm.1 * dm.2^2)
  let cutRange := Finset.range N
  let uncovered := cutRange \ candidates
  have ht : 0 < t := by dsimp [t]; omega
  have t5 : 1 ≤ t^5 := Nat.pow_pos ht
  have candCard : candidates.card ≤ D.card * t^3 := by
    exact Finset.card_image_le.trans (by simp)
  have jump {n : ℕ} (hn : n < N) : n.divisors.card ≤ 16*t^2 := by
    by_contra! large
    have hcube := Nat.pow_lt_pow_left large (by decide : 3 ≠ 0)
    have bound := divisor_count_cube_bound n
    have iden : (16*t^2)^3 = 4096*N := by dsimp [N]; ring
    rw [iden] at hcube
    omega
  have weight : missingWeight uncovered N ≤ (D.card * t^3) * (16*t^2) := by
    calc
      _ = ∑ n ∈ cutRange ∩ candidates, n.divisors.card := by
        rw [missingWeight, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n hn
        change n ∈ cutRange at hn
        simp [uncovered, hn]
      _ ≤ (cutRange ∩ candidates).card • (16*t^2) :=
        Finset.sum_le_card_nsmul _ _ _ (fun n hn => jump (Finset.mem_range.mp (Finset.mem_inter.mp hn).1))
      _ ≤ _ := Nat.mul_le_mul_right _ ((Finset.card_le_card Finset.inter_subset_right).trans candCard)
  have budget : a + missingWeight uncovered N < N := by
    have hmul := Nat.mul_le_mul_left a t5
    have hsum : a + 16*D.card < t := by dsimp [t]; omega
    have hlt := Nat.mul_lt_mul_of_pos_right hsum (Nat.pow_pos ht : 0 < t^5)
    calc
      a + missingWeight uncovered N ≤ a + (D.card * t^3) * (16*t^2) := Nat.add_le_add_left weight a
      _ ≤ (a + 16*D.card) * t^5 := by rw [Nat.add_mul]; nlinarith only [hmul]
      _ < t * t^5 := hlt
      _ = N := by dsimp [N]; ring
  obtain ⟨i, hi⟩ := hits_set_of_weight ha budget
  obtain ⟨inside, outside⟩ := Finset.mem_sdiff.mp hi
  have below := Finset.mem_range.mp inside
  refine ⟨i, ?_⟩
  intro d hd m heq
  have pos (k : ℕ) : 0 < h^[k] a := by
    induction k with
    | zero => exact ha
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact Nat.add_pos_left ih _
  have dpos : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hiPos := pos i
    rw [hz, zero_mul] at heq
    omega
  have msmall : m < t^3 := by
    apply lt_of_not_ge
    intro hm
    have h1 := Nat.pow_le_pow_left hm 2
    have h2 : m^2 ≤ d*m^2 := by simpa using Nat.mul_le_mul_right (m^2) dpos
    have eqN : (t^3)^2 = N := by dsimp [N]; ring
    omega
  exact outside (Finset.mem_image.mpr ⟨(d, m), Finset.mem_product.mpr
    ⟨hd, Finset.mem_range.mpr msmall⟩, heq.symm⟩)


theorem prefix_upper {a k d b : ℕ} (budget : a + k*d < b)
    (jump : ∀ n < b, n.divisors.card ≤ d) (i : ℕ) (hi : i ≤ k) :
    h^[i] a ≤ a+i*d := by
  induction i with
  | zero => simp
  | succ i ih =>
    have prev := ih (by omega)
    have le := Nat.mul_le_mul_right d (show i ≤ k by omega)
    have step := jump (h^[i] a) (by omega)
    rw [Function.iterate_succ_apply', h, Nat.succ_mul]
    omega

theorem square_gap {m n : ℕ} (lo : m^2 < n) (hi : n < (m+1)^2) :
    ¬ IsSquare n := by
  rintro ⟨s,eq⟩
  rw [← pow_two] at eq
  by_cases low : s ≤ m
  · have sq := Nat.pow_le_pow_left low 2
    omega
  · have sq := Nat.pow_le_pow_left (show m+1 ≤ s by omega) 2
    omega

private theorem finite_odd_double {a K : ℕ} (odd : Odd a)
    (avoid : ∀ i ≤ K, ¬ IsSquare (h^[i] a)) :
    ∀ i ≤ K, ∀ j ≤ K, h^[i] a ≠ h^[j] (2*a) := by
  have oddAt (i : ℕ) (hi : i ≤ K) : Odd (h^[i] a) := by
    induction i with
    | zero => exact odd
    | succ i ih =>
      have pos := iterate_bound odd.pos i
      have aPos := odd.pos
      have ev := Nat.not_odd_iff_even.mp (fun o =>
        avoid i (by omega) ((odd_divisor_count_iff_square (n:=h^[i] a) (by omega)).mp o))
      rw [Function.iterate_succ_apply', h]
      exact ev.odd_add (ih (by omega))
  have twice (j : ℕ) (hj : j ≤ K) : h^[j] (2*a) = 2*h^[j] a := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      exact double_step (oddAt j (by omega))
  intro i hi j hj eq
  obtain ⟨k,hk⟩ := oddAt i hi
  rw [twice j hj] at eq
  omega

private theorem jump_below_square {n t : ℕ} (ht : 0 < t) (hn : n < (t^3+1)^2) :
    n.divisors.card ≤ 32*t^2 := by
  have hm : 1 ≤ t^3 := Nat.pow_pos ht
  have cmp := Nat.pow_le_pow_left (show t^3+1 ≤ 2*t^3 by omega) 2
  rw [mul_pow] at cmp
  have bound := divisor_count_cube_bound n
  by_contra! big
  have cube := Nat.pow_lt_pow_left big (by decide : 3 ≠ 0)
  have scale : (32*t^2)^3 = 32768*(t^3)^2 := by ring
  rw [scale] at cube
  omega

private theorem prefix_budget {t K : ℕ} (ht : 0 < t) (small : 32*K ≤ t) :
    (t^3)^2+1 + K*(32*t^2) < (t^3+1)^2 := by
  have scaled := Nat.mul_le_mul_right (t^2) small
  have shift : K*(32*t^2) ≤ t^3 := by
    calc
      _ = (32*K)*t^2 := by ring
      _ ≤ t*t^2 := scaled
      _ = t^3 := by ring
  have expand : (t^3+1)^2 = (t^3)^2 + 2*t^3+1 := by ring
  have pos : 0 < t^3 := Nat.pow_pos ht
  omega

/-- For every finite horizon, an explicit odd start above any prescribed bound
avoids squares; neither prefix meets any term of the other prefix. -/
theorem long_disjoint_prefixes (K B : ℕ) :
    ∃ a : ℕ, B < a ∧ Odd a ∧
      (∀ i ≤ K, ¬ IsSquare (h^[i] a)) ∧
      (∀ i ≤ K, ∀ j ≤ K, h^[i] a ≠ h^[j] (2*a)) := by
  let t := 32*(K+B+1)
  have ht : 0 < t := by dsimp [t]; omega
  have lower : B < t := by dsimp [t]; omega
  have small : 32*K ≤ t := by dsimp [t]; omega
  have start := (Nat.le_self_pow (by decide : 3 ≠ 0) t).trans
    (Nat.le_self_pow (by decide : 2 ≠ 0) (t^3))
  let a := (t^3)^2+1
  have ab : B < a := Nat.lt_trans (lt_of_lt_of_le lower start) (Nat.lt_succ_self _)
  have evenT : Even t := ⟨16*(K+B+1), by dsimp [t]; omega⟩
  have aodd : Odd a := ((evenT.pow_of_ne_zero (by decide : 3 ≠ 0)).pow_of_ne_zero
    (by decide : 2 ≠ 0)).add_odd odd_one
  have budget := prefix_budget ht small
  have avoid (i : ℕ) (hi : i ≤ K) : ¬ IsSquare (h^[i] a) := by
    have ub := prefix_upper budget (fun _ => jump_below_square ht) i hi
    have le := Nat.mul_le_mul_right (32*t^2) hi
    have lb := iterate_bound aodd.pos i
    apply square_gap (m:=t^3)
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (Nat.le_add_right a i) lb)
    · exact lt_of_le_of_lt (ub.trans (Nat.add_le_add_left le a)) budget
  exact ⟨a, ab, aodd, avoid, finite_odd_double aodd avoid⟩

end Spiro
