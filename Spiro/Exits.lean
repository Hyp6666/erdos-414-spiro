import Spiro.Dilations
import Spiro.Sparse

namespace Spiro

/-- Every prime in the squarefree part contributes a factor 2 to the jump,
including primes dividing both the square part and the squarefree part. -/
theorem squarefree_part_jump {s t : ℕ} (hs : Squarefree s) (ht : 0 < t) :
    2 ^ s.primeFactors.card ∣ (t^2*s).divisors.card := by
  have nz : t^2*s ≠ 0 := mul_ne_zero (pow_ne_zero _ ht.ne') hs.ne_zero
  have sub : s.primeFactors ⊆ (t^2*s).primeFactors := by
    rw [Nat.primeFactors_mul (pow_ne_zero _ ht.ne') hs.ne_zero]
    exact Finset.subset_union_right
  rw [Nat.card_divisors nz]
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ (fun p => (t^2*s).factorization p+1) sub)
  have factors (p : ℕ) (hp : p ∈ s.primeFactors) : 2 ∣ (t^2*s).factorization p+1 := by
    have single := Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
    refine ⟨t.factorization p+1, ?_⟩
    simp [Nat.factorization_mul (pow_ne_zero _ ht.ne') hs.ne_zero, Nat.factorization_pow, single]
    omega
  simpa using Finset.prod_dvd_prod_of_dvd (s:=s.primeFactors) (f:=fun _ => (2:ℕ)) (fun p => (t^2*s).factorization p+1) factors

private theorem prime_times_square {x : ℕ} (hx : 0 < x) (jump : x.divisors.card % 4 = 2) :
    ∃ p t : ℕ, p.Prime ∧ x = p*t^2 := by
  obtain ⟨s,t,hs,ht,eq,sf⟩ := Nat.sq_mul_squarefree_of_pos hx
  have div := squarefree_part_jump sf ht
  rw [eq] at div
  have le : s.primeFactors.card ≤ 1 := by
    by_contra! big
    have four := dvd_trans (pow_dvd_pow (2:ℕ) (show 2 ≤ s.primeFactors.card by omega)) div
    omega
  have prod := Nat.prod_primeFactors_of_squarefree sf
  by_cases empty : s.primeFactors = ∅
  · simp [empty] at prod
    have square : IsSquare x := ⟨t, by simpa [← prod, pow_two] using eq.symm⟩
    have parity := (odd_divisor_count_iff_square hx).mpr square
    rw [Nat.odd_iff] at parity
    omega
  · have nonempty := Finset.nonempty_iff_ne_empty.mpr empty
    have card := Finset.card_pos.mpr nonempty
    obtain ⟨p,hp⟩ := Finset.card_eq_one.mp (show s.primeFactors.card = 1 by omega)
    have mem : p ∈ s.primeFactors := hp ▸ Finset.mem_singleton_self p
    have prime := Nat.prime_of_mem_primeFactors mem
    simp [hp] at prod
    exact ⟨p,t,prime,by rw [prod, Nat.mul_comm, eq]⟩

/-- Odd halves of first entries into 2 modulo 4. The two polynomial forms
describe all possible incoming vertices from outside that residue class. -/
def ExitHalf (a : ℕ) : Prop := Odd a ∧
  ((∃ t : ℕ, Odd t ∧ h (t^2) = 2*a) ∨
   (∃ p t : ℕ, p.Prime ∧ 4 ∣ p*t^2 ∧ h (p*t^2) = 2*a))

theorem exit_half_of_step {x a : ℕ} (pos : 0 < x) (outside : x % 4 ≠ 2)
    (odd : Odd a) (step : h x = 2*a) : ExitHalf a := by
  refine ⟨odd, ?_⟩
  obtain ⟨k,hk⟩ := odd
  have count : x+x.divisors.card = 2*a := step
  by_cases ox : Odd x
  · have dc : Odd x.divisors.card := by rw [Nat.odd_iff] at *; omega
    obtain ⟨t,eq⟩ := (odd_divisor_count_iff_square pos).mp dc
    have ot : Odd t := (Nat.odd_mul.mp (eq ▸ ox)).1
    rw [← pow_two] at eq
    exact Or.inl ⟨t,ot,eq ▸ step⟩
  · rw [Nat.odd_iff] at ox
    have four : 4 ∣ x := by omega
    obtain ⟨p,t,prime,eq⟩ := prime_times_square pos (by omega)
    exact Or.inr ⟨p,t,prime,eq ▸ four,eq ▸ step⟩

theorem exit_half_iff {a : ℕ} : ExitHalf a ↔
    Odd a ∧ ∃ x : ℕ, 0 < x ∧ x % 4 ≠ 2 ∧ h x = 2*a := by
  constructor
  · rintro ⟨oa, ⟨t,ot,eq⟩ | ⟨p,t,hp,four,eq⟩⟩
    · refine ⟨oa,t^2,pow_pos ot.pos _,?_,eq⟩
      have o : Odd (t^2) := ot.pow
      rw [Nat.odd_iff] at o
      omega
    · have nz : p*t^2 ≠ 0 := by
        intro z
        rw [z, show h 0 = 0 by decide] at eq
        have := oa.pos
        omega
      exact ⟨oa,p*t^2,Nat.pos_of_ne_zero nz,by omega,eq⟩
  · rintro ⟨o,x,hx,res,step⟩
    exact exit_half_of_step hx res o step

/-- The prime layers accounting for the main term of the candidate count. -/
theorem prime_layer_exit {p u : ℕ} (hp : p.Prime) (hu : 0 < u)
    (cop : p.Coprime (2*u)) : ExitHalf (2*u^2*p + ((2*u)^2).divisors.card) := by
  let a := 2*u^2*p + ((2*u)^2).divisors.card
  have pos : 0 < (2*u)^2 := pow_pos (by omega) _
  have countOdd := (odd_divisor_count_iff_square pos).mpr
    (show IsSquare ((2*u)^2) from ⟨2*u,by ring⟩)
  have odd : Odd a := ((even_two_mul (u^2)).mul_right p).add_odd countOdd
  refine ⟨odd,Or.inr ⟨p,2*u,hp,⟨p*u^2,by ring⟩,?_⟩⟩
  rw [h,(cop.pow_right 2).card_divisors_mul]
  have count : (p^1).divisors.card = 2 := by rw [Nat.divisors_prime_pow hp 1]; simp
  simp only [pow_one] at count
  rw [count]; ring

/-- Doubles of permanently odd paths. -/
private def DoubleOddTail (n : ℕ) : Prop :=
  ∃ u : ℕ, n = 2*u ∧ ∀ i : ℕ, Odd (h^[i] u)

private theorem residue_of_tail {n : ℕ} (mem : DoubleOddTail n) : n % 4 = 2 := by
  obtain ⟨u,rfl,oddAt⟩ := mem
  obtain ⟨v,hv⟩ := (show Odd u from oddAt 0)
  omega

private theorem closed_backward_in_two {x : ℕ} (res : x % 4 = 2)
    (succ : DoubleOddTail (h x)) : DoubleOddTail x := by
  let v := x/2
  have eq : x = 2*v := by dsimp [v]; omega
  have ov : Odd v := by rw [Nat.odd_iff]; dsimp [v]; omega
  obtain ⟨u,same,steady⟩ := succ
  rw [eq, double_step ov] at same
  have first : h v = u := by omega
  refine ⟨v,eq,?_⟩
  rintro (_ | i)
  · exact ov
  · rw [Function.iterate_succ_apply,first]
    exact steady i

/-- Starting from any sufficiently high multiple of four that joins a doubled
odd tail, follow the actual orbit to its first entry into such a tail. -/
theorem exit_witness_from_join {r a : ℕ} (hr : 0 < r) (four : 4 ∣ r)
    (allOdd : ∀ i : ℕ, Odd (h^[i] a)) (join : Meets r (2*a)) :
    ∃ i b : ℕ, h^[i+1] r = 2*b ∧ r < 2*b ∧ ExitHalf b ∧
      (∀ j : ℕ, Odd (h^[j] b)) ∧ ¬ Meets b (2*b) := by
  classical
  obtain ⟨s,t,meet⟩ := join
  have ex : ∃ j : ℕ, DoubleOddTail (h^[j] r) := by
    refine ⟨s, h^[t] a, meet.trans (iterate_double_of_all_odd allOdd t), ?_⟩
    intro j
    rw [← Function.iterate_add_apply]
    exact allOdd _
  have first := Nat.find_spec ex
  generalize hj : Nat.find ex = j at first
  cases j with
  | zero =>
    have rem := residue_of_tail first
    change r % 4 = 2 at rem
    omega
  | succ i =>
    let x := h^[i] r
    have outside : ¬ DoubleOddTail x := Nat.find_min ex (by omega)
    rw [Function.iterate_succ_apply'] at first
    change DoubleOddTail (h x) at first
    have res : x % 4 ≠ 2 := fun hx => outside (closed_backward_in_two hx first)
    obtain ⟨b,eq,ob⟩ := first
    have lb := iterate_bound hr i
    have pos : 0 < x := by dsimp [x]; omega
    have lt := step_gt pos
    have big : r < 2*b := by change r+i ≤ x at lb; omega
    exact ⟨i,b,by rw [Function.iterate_succ_apply']; exact eq,big,
      exit_half_of_step pos res (ob 0) eq,ob,disjoint_double_of_all_odd b ob⟩

theorem conjecture_iff_even_dilations_and_exit_halves :
    Conjecture ↔ (EvenDilationMeets 2 ∧ EvenDilationMeets 3) ∧
      ∃ B : ℕ, ∀ a > B, ExitHalf a → ∃ j : ℕ, IsSquare (h^[j] a) := by
  constructor
  · intro hc
    obtain ⟨hits,joins⟩ := conjecture_iff_square_hitting_and_even_dilations.mp hc
    exact ⟨joins,0, fun a _ seed => hits a seed.1⟩
  · rintro ⟨joins,B,test⟩
    apply conjecture_iff_square_hitting_and_even_dilations.mpr
    refine ⟨?_, joins⟩
    intro a odd
    by_contra! avoids
    have allOdd := (odd_orbit_iff_avoids_squares odd).mpr avoids
    let r := 4*(B+1)
    have rp : 0 < r := by dsimp [r]; omega
    have even := even_coalescence_iff_even_dilations.mpr joins r (2*a) rp
      (Nat.mul_pos (by decide) odd.pos) ((by decide : Even (4:ℕ)).mul_right (B+1)) (even_two_mul a)
    obtain ⟨_,b,_,large,exitB,ob,_⟩ := exit_witness_from_join rp ⟨B+1,rfl⟩ allOdd even
    have := (odd_orbit_iff_avoids_squares (ob 0)).mp ob
    obtain ⟨j,sq⟩ := test b (by dsimp [r] at large; omega) exitB
    exact this j sq

noncomputable def earlySquareStarts (N k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (fun a => ∃ j ∈ Finset.range (k+1), IsSquare (h^[j] a))

/-- Deterministic finite-horizon estimate, including all odd candidate seeds.
A square hit by time k must lie at most k*d above the start. -/
theorem early_square_count {N M k d : ℕ} (budget : N+k*d < M)
    (jump : ∀ n < M, n.divisors.card ≤ d) :
    (earlySquareStarts N k).card ≤
        (M.sqrt+1)*(k*d+1) := by
  classical
  let pairs := Finset.range (M.sqrt+1) ×ˢ Finset.range (k*d+1)
  let intervals := pairs.image (fun se : ℕ × ℕ => se.1^2-se.2)
  have sub : earlySquareStarts N k ⊆ intervals := by
    intro a ha
    unfold earlySquareStarts at ha
    obtain ⟨inside,j,hj,s,sq⟩ := (@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp ha
    obtain ⟨pos,le⟩ := Finset.mem_Icc.mp inside
    have jk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have upper := prefix_upper (a:=a) (k:=k) (d:=d) (b:=M) (by omega) jump j jk
    have lower := iterate_bound pos j
    have prod := Nat.mul_le_mul_right d jk
    rw [← pow_two] at sq
    have root : s ≤ M.sqrt := Nat.le_sqrt.mpr (by rw [← pow_two]; omega)
    refine Finset.mem_image.mpr ⟨(s,s^2-a), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩
    · change s^2-(s^2-a) = a
      omega
  calc
    _ ≤ intervals.card := Finset.card_le_card sub
    _ ≤ pairs.card := Finset.card_image_le
    _ = _ := by simp [pairs]


/-- The absolute gap and lower coordinate after the lower runner takes its
actual divisor-count step. The equality also covers a meeting. -/
theorem lower_runner_update (n g : ℕ) :
    min (h n) (n + g) = n + min n.divisors.card g ∧
      ((max (h n) (n + g) : ℕ) : ℤ) - min (h n) (n + g) =
        |(n.divisors.card : ℤ) - g| := by
  change min (n + n.divisors.card) (n + g) = _ ∧ _
  by_cases le : n.divisors.card ≤ g
  · have sign : (n.divisors.card : ℤ) - g ≤ 0 := by omega
    simp only [h, min_eq_left (Nat.add_le_add_left le n), min_eq_left le,
      max_eq_right (Nat.add_le_add_left le n), abs_of_nonpos sign, Nat.cast_add]
    exact ⟨trivial, by ring⟩
  · have gle : g ≤ n.divisors.card := by omega
    have sign : 0 ≤ (n.divisors.card : ℤ) - g := by omega
    simp only [h, min_eq_right (Nat.add_le_add_left gle n), min_eq_right gle,
      max_eq_left (Nat.add_le_add_left gle n), abs_of_nonneg sign, Nat.cast_add]
    exact ⟨trivial, by ring⟩

/-- Finite, exact form of the quadratic gap budget, including both endpoint
terms. The gap recursion is supplied by lower_runner_update for a real race. -/
theorem lower_runner_square_balance (d g : ℕ → ℤ)
    (update : ∀ i, g (i + 1) = |d i - g i|) (N : ℕ) :
    2 * (∑ i ∈ Finset.range N, d i * g i) + (g N)^2 =
      (∑ i ∈ Finset.range N, (d i)^2) + (g 0)^2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, update N, sq_abs]
    linarith [show (d N - g N)^2 = (d N)^2 - 2 * (d N * g N) +
      (g N)^2 by ring]


/-- A pair of actual edges bounds the number of sample times and nonnegative
lags that can see those two sources, regardless of either ray's history. -/
theorem lag_pairs_per_source_pair (n m : ℕ) (samples : Finset (ℕ × ℕ))
    (crosses : ∀ p ∈ samples, n < p.1 ∧ p.1 ≤ h n ∧
      m < p.1 + p.2 ∧ p.1 + p.2 ≤ h m) :
    samples.card ≤ n.divisors.card * m.divisors.card := by
  let observations : ℕ × ℕ → ℕ × ℕ := fun p => (p.1, p.1 + p.2)
  let box := Finset.Ioc n (h n) ×ˢ Finset.Ioc m (h m)
  have into : ∀ p ∈ samples, observations p ∈ box := by
    intro p hp
    obtain ⟨hn, hn', hm, hm'⟩ := crosses p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨hn, hn'⟩,
      Finset.mem_Ioc.mpr ⟨hm, hm'⟩⟩
  have injective : Function.Injective observations := by
    rintro ⟨a,b⟩ ⟨x,y⟩ eq
    change (a, a+b) = (x, x+y) at eq
    obtain ⟨rfl, sum⟩ := Prod.mk.inj eq
    have same : b = y := Nat.add_left_cancel sum
    simp [same]
  have bound := Finset.card_le_card_of_injOn observations into injective.injOn
  simpa [box,h] using bound


/-- Moving the lowest runner changes its absolute distances to the other
pending points, exactly accounting for all of its overshoots at once. -/
theorem lower_runner_spread_delta {ι : Type*} (s : Finset ι) (d : ℤ) (g : ι → ℤ) :
    (∑ i ∈ s, (|d - g i| - g i)) =
      2 * (∑ i ∈ s, max (d - g i) 0) - (s.card : ℤ) * d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      Finset.card_insert_of_not_mem ha, ih]
    push_cast
    by_cases positive : 0 ≤ d - g a
    · rw [abs_of_nonneg positive, max_eq_left positive]
      ring
    · have negative : d - g a ≤ 0 := by omega
      rw [abs_of_nonpos negative, max_eq_right negative]
      ring

end Spiro
