import Spiro.Windows
import Spiro.Sparse
import Mathlib.Data.Nat.Choose.Cast

namespace Spiro

private def primeFee : ℕ → ℕ
  | 2 => 41
  | 3 => 10
  | 5 => 4
  | 7 => 3
  | 11 => 2
  | 13 => 2
  | _ => 1

private theorem large_prime_fee {p : ℕ} (hp : 16 ≤ p) : primeFee p = 1 := by
  simp [primeFee, show p ≠ 2 by omega, show p ≠ 3 by omega, show p ≠ 5 by omega,
    show p ≠ 7 by omega, show p ≠ 11 by omega, show p ≠ 13 by omega]

private theorem fourth_local {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (e+1)^4 ≤ primeFee p * p^e := by
  by_cases small : p < 16
  · have base : ∀ u : Fin 16, ∀ v : Fin 6, u.val.Prime →
        (v.val+1)^4 ≤ primeFee u.val * u.val^v.val := by decide
    induction e with
    | zero => exact base ⟨p,small⟩ 0 hp
    | succ e ih =>
      by_cases he : e+1 < 6
      · exact base ⟨p,small⟩ ⟨e+1,he⟩ hp
      · obtain ⟨k,rfl⟩ : ∃ k, e = k+5 := ⟨e-5,by omega⟩
        calc
          _ ≤ 2*(k+5+1)^4 := by ring_nf; omega
          _ ≤ p*(primeFee p * p^(k+5)) := Nat.mul_le_mul hp.two_le ih
          _ = _ := by rw [pow_succ]; ring
  · rw [large_prime_fee (by omega),one_mul]
    calc
      _ ≤ (2^e)^4 := Nat.pow_le_pow_left e.lt_two_pow_self 4
      _ = (2^4)^e := pow_right_comm _ _ _
      _ ≤ _ := Nat.pow_le_pow_left (by omega) e

/-- Uniform jump bound; constants for the six primes below 16 are multiplied once. -/
theorem divisor_count_fourth_bound (n : ℕ) : n.divisors.card^4 ≤ 19680*n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · decide
  let low := n.primeFactors.filter (· < 16)
  have fee : n.primeFactors.prod primeFee = low.prod primeFee := by
    symm
    apply Finset.prod_subset (Finset.filter_subset _ _)
    intro p mem out
    exact large_prime_fee (by by_contra! h; exact out (Finset.mem_filter.mpr ⟨mem,h⟩))
  have sub : low ⊆ Finset.range 16 := fun _ hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  have cost : n.primeFactors.prod primeFee ≤ 19680 := by
    rw [fee]
    calc
      _ ≤ (Finset.range 16).prod primeFee := by
        apply Finset.prod_le_prod_of_subset_of_one_le' sub
        intro p mem _
        have all : ∀ u : Fin 16, 1 ≤ primeFee u.val := by decide
        exact all ⟨p,Finset.mem_range.mp mem⟩
      _ = _ := by decide
  calc
    _ = ∏ p ∈ n.primeFactors, (n.factorization p+1)^4 := by
      rw [Nat.card_divisors hn.ne', Finset.prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors, primeFee p * p^(n.factorization p) :=
      Finset.prod_le_prod' fun p hp => fourth_local (Nat.prime_of_mem_primeFactors hp) _
    _ = n.primeFactors.prod primeFee * n := by
      rw [Finset.prod_mul_distrib]
      exact congrArg (_ * ·) (Nat.factorization_prod_pow_eq_self hn.ne')
    _ ≤ _ := Nat.mul_le_mul_right n cost

/-- A common vertex of a complete entrance window is on every earlier positive orbit. -/
theorem hits_of_sync_window {t L z a : ℕ} (pos : 0 < a) (bound : a ≤ t+L)
    (entry : ∀ n < t, h n ≤ t+L) (hits : ∀ n ∈ Finset.Icc t (t+L), ∃ j, h^[j] n = z) :
    ∃ j, h^[j] a = z := by
  by_cases below : a < t
  · obtain ⟨j,mem⟩ := orbit_enters_window pos below entry
    obtain ⟨k,hk⟩ := hits _ mem
    exact ⟨k+j,by rwa [Function.iterate_add_apply]⟩
  · exact hits a (Finset.mem_Icc.mpr ⟨by omega,bound⟩)

/-- The centre in a common-multiple construction skips the next W sites. -/
theorem centre_skips_window {t W : ℕ} (large : W < t)
    (multiples : ∀ d, 0 < d → d ≤ W → d ∣ t) : t+W < h t := by
  let I := Finset.Icc 1 W
  have sub : insert t I ⊆ t.divisors := by
    intro d mem
    rcases Finset.mem_insert.mp mem with rfl | inside
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    · have b := Finset.mem_Icc.mp inside
      exact Nat.mem_divisors.mpr ⟨multiples d b.1 b.2, by omega⟩
  have outside : t ∉ I := fun ht => (Nat.not_le_of_gt large) (Finset.mem_Icc.mp ht).2
  have count := Finset.card_le_card sub
  rw [Finset.card_insert_of_not_mem outside] at count
  have size : I.card = W := by simp [I]
  dsimp [h]
  omega

private theorem twice_divisors_le_add_two {d : ℕ} (pos : 0 < d) :
    2 * d.divisors.card ≤ d+2 := by
  have sub : d.properDivisors ⊆ Finset.Icc 1 (d/2) := by
    intro a mem
    obtain ⟨k,big,eq⟩ := (Nat.mem_properDivisors_iff_exists pos.ne').mp mem
    have bound := Nat.mul_le_mul_left a big
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_properDivisors mem, by
      have : 2*a ≤ d := by simpa [eq, Nat.mul_comm] using bound
      omega⟩
  have count := Finset.card_le_card sub
  rw [Nat.card_Icc] at count
  rw [← Nat.insert_self_properDivisors pos.ne', Finset.card_insert_of_not_mem
    Nat.properDivisors.not_self_mem]
  omega

/-- A prime cofactor at every negative offset captures those starts in the
closed synchronizing window, even when the centre jumps over its interior. -/
theorem hits_from_prime_cofactors {t W A z a : ℕ} (width : 2 ≤ W) (pos : 0 < a)
    (within : t-A ≤ a ∧ a ≤ t+W)
    (primes : ∀ d, 0 < d → d ≤ A → d < t →
      ∃ p : ℕ, p.Prime ∧ d.Coprime p ∧ t-d = d*p)
    (hits : ∀ n ∈ Finset.Icc t (t+W), ∃ i, h^[i] n = z) :
    ∃ i, h^[i] a = z := by
  suffices reach : ∀ k n, t-n = k → 0 < n → t-A ≤ n → n ≤ t+W →
      ∃ i, h^[i] n = z from reach _ a rfl pos within.1 within.2
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n distance hn low high
    by_cases inside : t ≤ n
    · exact hits n (Finset.mem_Icc.mpr ⟨inside,high⟩)
    · have gap : 0 < t-n := by omega
      obtain ⟨p,hp,cop,factor⟩ := primes (t-n) gap (by omega) (by omega)
      have e : t-(t-n) = n := by omega
      rw [e] at factor
      have count : n.divisors.card = (t-n).divisors.card*2 := by
        conv_lhs => rw [factor, cop.card_divisors_mul]
        rw [hp.divisors]
        simp [hp.ne_one.symm]
      have short := twice_divisors_le_add_two gap
      have bound : h n ≤ t+W := by dsimp [h]; omega
      have grow := step_gt hn
      obtain ⟨i,eq⟩ := ih (t-h n) (by omega) (h n) rfl (by omega) (by omega) bound
      exact ⟨i+1,eq⟩

/-- Three ordered cuts. A crossing of the first cut must be even, a crossing
of the middle cut must be 2 modulo 4, and the latter class cannot skip the
last cut. The crossing conditions only refer to single arithmetic steps. -/
theorem hits_of_three_cuts_for {f : ℕ → ℕ}
    (growth : ∀ {n}, 0 < n → n < f n) {S y z : ℕ} (ordered : S < y ∧ y < z)
    (early : ∀ n, 0 < n → n ≤ S → S < f n → Even (f n) ∧ f n ≤ y)
    (band : ∀ n, S < n → n ≤ y → Even n → Even (f n) ∧ f n ≤ z)
    (four : ∀ n, S < n → n ≤ y → n % 4 = 0 → y < f n → f n % 4 = 2)
    (two : ∀ n, S < n → n < z → n % 4 = 2 → y < f n → f n % 4 = 2)
    (last : ∀ n, y < n → n < z → n % 4 = 2 → f n ≤ z)
    {a : ℕ} (pos : 0 < a) (start : a ≤ S) : ∃ i, f^[i] a = z := by
  let allowed (n : ℕ) := n ≤ S ∨ (n ≤ y ∧ Even n) ∨ (y < n ∧ n % 4 = 2)
  have step (n : ℕ) (hn : 0 < n) (lt : n < z) (ok : allowed n) :
      f n ≤ z ∧ allowed (f n) := by
    by_cases first : n ≤ S
    · by_cases below : f n ≤ S
      · exact ⟨by omega, Or.inl below⟩
      · obtain ⟨even, short⟩ := early n hn first (by omega)
        exact ⟨by omega, Or.inr (Or.inl ⟨short, even⟩)⟩
    · rcases ok with small | ⟨mid, even⟩ | ⟨late, residue⟩
      · contradiction
      · obtain ⟨nextEven, short⟩ := band n (by omega) mid even
        by_cases inside : f n ≤ y
        · exact ⟨short, Or.inr (Or.inl ⟨inside, nextEven⟩)⟩
        · refine ⟨short, Or.inr (Or.inr ⟨by omega, ?_⟩)⟩
          rcases even with ⟨k, hk⟩
          rcases (show n % 4 = 0 ∨ n % 4 = 2 by omega) with zero | twice
          · exact four n (by omega) mid zero (by omega)
          · exact two n (by omega) lt twice (by omega)
      · have grows := growth hn
        exact ⟨last n late lt residue, Or.inr (Or.inr
          ⟨by omega, two n (by omega) lt residue (by omega)⟩)⟩
  have hit (d n : ℕ) (dist : z - n = d) (hn : 0 < n) (hz : n ≤ z)
      (ok : allowed n) : ∃ i, f^[i] n = z := by
    induction d using Nat.strong_induction_on generalizing n with
    | h d ih =>
      by_cases done : n = z
      · exact ⟨0, done⟩
      · obtain ⟨short, next⟩ := step n hn (by omega) ok
        have grows := growth hn
        obtain ⟨i, eq⟩ := ih (z - f n) (by omega) (f n) rfl (by omega) short next
        exact ⟨i+1, eq⟩
  exact hit (z-a) a rfl pos (by omega) (Or.inl start)

theorem hits_of_three_cuts {S y z : ℕ} (ordered : S < y ∧ y < z)
    (early : ∀ n, 0 < n → n ≤ S → S < h n → Even (h n) ∧ h n ≤ y)
    (band : ∀ n, S < n → n ≤ y → Even n → Even (h n) ∧ h n ≤ z)
    (four : ∀ n, S < n → n ≤ y → n % 4 = 0 → y < h n → h n % 4 = 2)
    (two : ∀ n, S < n → n < z → n % 4 = 2 → y < h n → h n % 4 = 2)
    (last : ∀ n, y < n → n < z → n % 4 = 2 → h n ≤ z)
    {a : ℕ} (pos : 0 < a) (start : a ≤ S) : ∃ i, h^[i] a = z :=
  hits_of_three_cuts_for step_gt ordered early band four two last pos start

/-- Arithmetic data at an odd square, a multiple of four and twice an odd
integer. All tests are on individual integers and their increments. -/
structure StepCuts (d : ℕ → ℕ) (S y b D : ℕ) : Prop where
  square : IsSquare S
  oddStart : Odd S
  fourCenter : y % 4 = 0
  firstGap : S + D < y
  lastGap : y + D < 2*b
  jump : ∀ n < 2*b, d n ≤ D
  squareFreeBand : ∀ n < 2*b, S < n + D → n ≠ S → ¬ IsSquare n
  noTwiceSquare : ∀ u, 2*u < 2*b → y < 2*u + D → ¬ IsSquare u
  oddLeft : ∀ n < S, Odd n → d n ≤ S-n
  fourLeft : ∀ n < y, n % 4 = 0 → n+4 ≠ y → d n ≤ y-n
  beforeCenter : d (y-4) ≤ 6
  atCenter : d y % 4 = 2
  lastLeft : ∀ u < b, Odd u → d u ≤ b-u

theorem StepCuts.hits {d : ℕ → ℕ} {S y b D a : ℕ} (c : StepCuts d S y b D)
    (positive : ∀ {n}, 0 < n → 0 < d n)
    (squareParity : ∀ {n}, 0 < n → (Odd (d n) ↔ IsSquare n))
    (twice : ∀ {u}, Odd u → 2*u+d (2*u) = 2*(u+d u))
    (ha : 0 < a) (small : a ≤ S) : ∃ i, (fun n => n+d n)^[i] a = 2*b := by
  have gap := c.firstGap
  have gap' := c.lastGap
  have evenCard (n : ℕ) (pos : 0 < n) (ns : ¬ IsSquare n) : Even (d n) :=
    Nat.not_odd_iff_even.mp (fun odd => ns ((squareParity pos).mp odd))
  have halfOdd (n : ℕ) (r : n % 4 = 2) : Odd (n/2) := Nat.odd_iff.mpr (by omega)
  apply hits_of_three_cuts_for (f := fun n => n+d n) (S := S) (y := y)
    (fun hn => Nat.lt_add_of_pos_right (positive hn)) (by omega) _ _ _ _ _ ha small
  · intro n pos low crosses
    have bound := c.jump n (by omega)
    change S < n + d n at crosses
    change Even (n + d n) ∧ n + d n ≤ y
    refine ⟨?_, by omega⟩
    by_cases eq : n = S
    · subst n
      exact c.oddStart.add_odd ((squareParity pos).mpr c.square)
    · have ev : Even n := Nat.not_odd_iff_even.mp (fun odd => by
        have := c.oddLeft n (by omega) odd
        omega)
      exact ev.add (evenCard n pos (c.squareFreeBand n (by omega) (by omega) eq))
  · intro n lo hi ev
    have bound := c.jump n (by omega)
    exact ⟨ev.add (evenCard n (by omega) (c.squareFreeBand n (by omega) (by omega)
      (by omega))), by change n + d n ≤ 2*b; omega⟩
  · intro n lo hi residue crosses
    change y < n + d n at crosses
    change (n + d n) % 4 = 2
    by_cases eq : n = y
    · subst n
      have := c.atCenter
      omega
    by_cases near : n+4 = y
    · have prev := c.beforeCenter
      rw [show y-4 = n by omega] at prev
      have ep := evenCard n (by omega) (c.squareFreeBand n (by omega) (by omega) (by omega))
      obtain ⟨k, hk⟩ := ep
      omega
    · have := c.fourLeft n (by omega) residue near
      omega
  · intro n lo hi residue crosses
    have bound := c.jump n hi
    change y < n + d n at crosses
    have half := halfOdd n residue
    have eq : 2*(n/2) = n := by omega
    have ns := c.noTwiceSquare (n/2) (by omega) (by omega)
    have ev := evenCard (n/2) (by omega) ns
    have hh := twice half
    rw [eq] at hh
    change (n + d n) % 4 = 2
    rw [hh]
    rw [Nat.odd_iff] at half
    rw [Nat.even_iff] at ev
    omega
  · intro n _ hi residue
    have half := halfOdd n residue
    have eq : 2*(n/2) = n := by omega
    have hh := twice half
    rw [eq] at hh
    change n + d n ≤ 2*b
    rw [hh]
    have := c.lastLeft (n/2) (by omega) half
    omega

/-- Arithmetic data at an odd square, a multiple of four and twice an odd
integer. All tests are on individual integers and their divisors. -/
structure DivisorCuts (S y b D : ℕ) : Prop where
  square : IsSquare S
  oddStart : Odd S
  fourCenter : y % 4 = 0
  firstGap : S + D < y
  lastGap : y + D < 2*b
  jump : ∀ n < 2*b, n.divisors.card ≤ D
  squareFreeBand : ∀ n < 2*b, S < n + D → n ≠ S → ¬ IsSquare n
  noTwiceSquare : ∀ u, 2*u < 2*b → y < 2*u + D → ¬ IsSquare u
  oddLeft : ∀ n < S, Odd n → n.divisors.card ≤ S-n
  fourLeft : ∀ n < y, n % 4 = 0 → n+4 ≠ y → n.divisors.card ≤ y-n
  beforeCenter : (y-4).divisors.card = 6
  atCenter : y.divisors.card % 4 = 2
  lastLeft : ∀ u < b, Odd u → u.divisors.card ≤ b-u

theorem DivisorCuts.hits {S y b D a : ℕ} (c : DivisorCuts S y b D)
    (ha : 0 < a) (small : a ≤ S) : ∃ i, h^[i] a = 2*b := by
  have cuts : StepCuts (fun n => n.divisors.card) S y b D :=
    ⟨c.square, c.oddStart, c.fourCenter, c.firstGap, c.lastGap, c.jump,
     c.squareFreeBand, c.noTwiceSquare, c.oddLeft, c.fourLeft, c.beforeCenter.le,
     c.atCenter, c.lastLeft⟩
  exact cuts.hits (fun hn => Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩)
    odd_divisor_count_iff_square (fun hu => double_step hu) ha small

/-- Arbitrarily far arithmetic cuts settle the original two-orbit statement. -/
theorem conjecture_of_divisor_cuts
    (cuts : ∀ N, ∃ S y b D, N ≤ S ∧ DivisorCuts S y b D) : Conjecture := by
  intro a b ha hb
  obtain ⟨S, y, u, D, reach, c⟩ := cuts (max a b)
  obtain ⟨i, hi⟩ := c.hits ha ((le_max_left a b).trans reach)
  obtain ⟨j, hj⟩ := c.hits hb ((le_max_right a b).trans reach)
  exact ⟨i, j, hi.trans hj.symm⟩

/-- A synchronized interval strictly left of a centre can be extended to the
left whenever the additional sources stay strictly below that centre. -/
theorem hits_from_left_interval {t K U z a : ℕ} (pos : 0 < a)
    (start : t-K ≤ a ∧ a < t)
    (short : ∀ n, t-K ≤ n → n < t-U → h n < t)
    (core : ∀ n ∈ Finset.Ico (t-U) t, ∃ i, h^[i] n = z) :
    ∃ i, h^[i] a = z := by
  suffices reach : ∀ d n : ℕ, t-n = d → 0 < n → t-K ≤ n → n < t →
      ∃ i, h^[i] n = z from reach _ a rfl pos start.1 start.2
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro n dist hn low high
    by_cases inside : t-U ≤ n
    · exact core n (Finset.mem_Ico.mpr ⟨inside, high⟩)
    · have grow := step_gt hn
      have small := short n low (by omega)
      obtain ⟨i, eq⟩ := ih (t-h n) (by omega) (h n) rfl (by omega) (by omega) small
      exact ⟨i+1, eq⟩

/-- A long jump from the depth-j image is harmless if its landing already
has a forward route to the target. -/
theorem hits_of_recovered_left_interval {t K z a j : ℕ} (pos : 0 < a)
    (early : h^[j] a < t-K)
    (recover : ∀ n < t-K, (∃ b > 0, h^[j] b = n) →
      h n < t ∨ ∃ v, h^[v] (h n) = z)
    (localHits : ∀ n ∈ Finset.Ico (t-K) t, ∃ i, h^[i] n = z) :
    ∃ i, h^[i] a = z := by
  let x := h^[j] a
  have xp : 0 < x := by have := iterate_bound pos j; dsimp [x]; omega
  have crossing : ∃ k, t-K ≤ h^[k] x := ⟨t, by have := iterate_bound xp t; omega⟩
  have reached := Nat.find_spec crossing
  generalize eqk : Nat.find crossing = k at reached
  cases k with
  | zero => exact (Nat.not_le_of_lt early reached).elim
  | succ i =>
    have small := Nat.lt_of_not_ge (Nat.find_min crossing (show i < Nat.find crossing by omega))
    have deep : h^[j] (h^[i] a) = h^[i] x := by
      dsimp [x]
      rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
    have safe := recover _ small ⟨_, by have := iterate_bound pos i; omega, deep⟩
    rw [Function.iterate_succ_apply'] at reached
    obtain ⟨v, hv⟩ := safe.elim (fun high => localHits _
      (Finset.mem_Ico.mpr ⟨reached, high⟩)) id
    refine ⟨v+(i+1+j), ?_⟩
    simpa only [Function.iterate_add_apply, Function.iterate_succ_apply', x] using hv

/-- It suffices to exclude jumps across the entire synchronized interval in
the depth-j image. -/
theorem hits_of_left_interval_deep_entry {t K z a j : ℕ} (pos : 0 < a)
    (early : h^[j] a < t-K)
    (short : ∀ n < t-K, (∃ b > 0, h^[j] b = n) → h n < t)
    (localHits : ∀ n ∈ Finset.Ico (t-K) t, ∃ i, h^[i] n = z) :
    ∃ i, h^[i] a = z :=
  hits_of_recovered_left_interval pos early (fun n low deep => Or.inl (short n low deep)) localHits

/-- A sparse set of certified landings suffices at a point cut. Only
crossing edges from the depth-j image are relevant. -/
theorem hits_of_certified_deep_crossings (E : Finset ℕ) {t z a j : ℕ} (pos : 0 < a)
    (early : h^[j] a < t)
    (cross : ∀ n < t, (∃ b > 0, h^[j] b = n) → t ≤ h n → h n ∈ E)
    (cert : ∀ w ∈ E, ∃ v, h^[v] w = z) : ∃ i, h^[i] a = z := by
  apply hits_of_recovered_left_interval (t:=t) (K:=0) pos (by simpa using early)
  · intro n low deep
    by_cases short : h n < t
    · exact Or.inl short
    · exact Or.inr (cert _ (cross _ (by simpa using low) deep (by omega)))
  · simp

/-- Two generations of ancestry can be tested by two shifted divisor values. -/
theorem two_step_preimage_iff (n : ℕ) :
    (∃ a > 0, h^[2] a = n) ↔
      ∃ e f : ℕ, 0 < e ∧ 0 < f ∧ e+f < n ∧
        (n-e).divisors.card = e ∧ (n-e-f).divisors.card = f := by
  constructor
  · rintro ⟨a, ha, hn⟩
    let m := h a
    have mp : 0 < m := ha.trans (step_gt ha)
    have mf : m = a + a.divisors.card := rfl
    have ne : n = m + m.divisors.card := hn.symm
    have g₁ := step_gt ha
    have g₂ := step_gt mp
    change a < a + a.divisors.card at g₁
    change m < m + m.divisors.card at g₂
    exact ⟨m.divisors.card, a.divisors.card, by omega, by omega, by omega,
      by rw [show n-m.divisors.card = m by omega],
      by rw [show n-m.divisors.card-a.divisors.card = a by omega]⟩
  · rintro ⟨e, f, he, hf, small, last, first⟩
    refine ⟨n-e-f, by omega, ?_⟩
    have edge : h (n-e-f) = n-e := by dsimp [h]; omega
    change h (h (n-e-f)) = n
    rw [edge]
    dsimp [h]
    omega

/-- The truncated alternating sum on a nonempty fibre has an exact remainder. -/
theorem alternating_choose_prefix (n m : ℕ) :
    (∑ i ∈ Finset.range (m+1), (-1 : ℤ)^i * ((n+1).choose i : ℤ)) =
      (-1 : ℤ)^m * (n.choose m : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ', Nat.cast_add, pow_succ]
    ring

/-- A pair of consecutive integer roots gives a nonnegative factor even at
the two integers next to the change of sign. -/
private theorem consecutive_product_nonneg (x a : ℤ) : 0 ≤ (x-a)*(x-(a+1)) := by
  rcases le_or_gt x a with left | right
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

/-- The integer-valued empty-fibre minorants used for two and four
generations. The right-hand sides vanish at every positive fibre size. -/
theorem occupancy_minorants (n : ℕ) :
    (1-(n:ℤ)) * ((n-3)*(n-4)) * ((n-7)*(n-8)) ≤ (if n=0 then 672 else 0) ∧
    (1-(n:ℤ)) * ((n-7)*(n-8)) ≤ (if n=0 then 56 else 0) := by
  rcases n.eq_zero_or_pos with rfl | pos
  · decide
  have left : (1:ℤ)-(n:ℤ) ≤ 0 := by omega
  have first := consecutive_product_nonneg (n:ℤ) 3
  have second := consecutive_product_nonneg (n:ℤ) 7
  simp only [if_neg pos.ne']
  exact ⟨mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg left first) second,
    mul_nonpos_of_nonpos_of_nonneg left second⟩

/-- Factorial-moment coefficients of the two- and four-generation scores. -/
theorem occupancy_binomial_expansions (n : ℕ) :
    1-(1-(n:ℚ))*((n-3)*(n-4))*((n-7)*(n-8))/672 =
      (n.choose 1 : ℚ)-51/56*n.choose 2+41/56*n.choose 3-13/28*n.choose 4+5/28*n.choose 5 ∧
    1-(1-(n:ℚ))*((n-7)*(n-8))/56 =
      (n.choose 1 : ℚ)-13/28*n.choose 2+3/28*n.choose 3 := by
  constructor <;> norm_num [Nat.cast_choose_eq_descPochhammer_div, Nat.factorial,
    descPochhammer_succ_eval] <;> ring

/-- A seed completing j steps below a cut supplies a deep crossing in its
own residue if every source of that residue preserves it up to the cut. -/
theorem deep_crossing_in_preserved_residue {a t m j : ℕ} (pos : 0 < a)
    (early : h^[j] a < t)
    (preserve : ∀ n, a ≤ n → n < t → n % m = a % m → m ∣ n.divisors.card) :
    ∃ n b : ℕ, 0 < b ∧ h^[j] b = n ∧ n < t ∧ t ≤ h n ∧
      n % m = a % m ∧ h n % m = a % m := by
  have kept : ∀ i : ℕ, h^[i] a < t → h^[i] a % m = a % m := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro high
      rw [Function.iterate_succ_apply'] at high ⊢
      have lower := iterate_bound pos i
      have ip : 0 < h^[i] a := by omega
      have grow := step_gt ip
      have prev := ih (by omega)
      have dvd := preserve _ (by omega) (by omega) prev
      change (h^[i] a + (h^[i] a).divisors.card) % m = a % m
      simpa [Nat.add_mod, Nat.mod_eq_zero_of_dvd dvd] using prev
  let x := h^[j] a
  have xp : 0 < x := by have := iterate_bound pos j; dsimp [x]; omega
  have crossing : ∃ k, t ≤ h^[k] x := ⟨t, by have := iterate_bound xp t; omega⟩
  have reached := Nat.find_spec crossing
  generalize eqk : Nat.find crossing = k at reached
  cases k with
  | zero => exact (Nat.not_le_of_lt early reached).elim
  | succ i =>
    have small := Nat.lt_of_not_ge (Nat.find_min crossing (show i < Nat.find crossing by omega))
    rw [Function.iterate_succ_apply'] at reached
    have expn : h^[i+j] a = h^[i] x := by rw [Function.iterate_add_apply]
    have deep : h^[j] (h^[i] a) = h^[i] x := by
      rw [← Function.iterate_add_apply, Nat.add_comm, expn]
    have res := kept (i+j) (expn ▸ small)
    rw [expn] at res
    have low : a ≤ h^[i] x := by
      have := iterate_bound pos (i+j)
      rw [expn] at this
      omega
    have dvd := preserve _ low small res
    refine ⟨h^[i] x, h^[i] a, by have := iterate_bound pos i; omega,
      deep, small, reached, res, ?_⟩
    change (h^[i] x + (h^[i] x).divisors.card) % m = a % m
    simpa [Nat.add_mod, Nat.mod_eq_zero_of_dvd dvd] using res

/-- If a specified subset of the crossing sources flows into a finite target
set, its source count can be replaced by the target count in a component
budget, including when the representatives do not visit the specified subset. -/
theorem grouped_crossing_budget (S E F T : Finset ℕ)
    (sub : F ⊆ E)
    (cover : ∀ a ∈ S, ∃ e ∈ E, ∃ i : ℕ, h^[i] a = e)
    (grouped : ∀ e ∈ F, ∃ v ∈ T, ∃ j : ℕ, h^[j] e = v)
    (separate : ∀ a ∈ S, ∀ b ∈ S, Meets a b → a = b) :
    S.card + F.card ≤ E.card + T.card := by
  classical
  have witness (a : S) : ∃ v ∈ (E \ F) ∪ T, ∃ j : ℕ, h^[j] a.val = v := by
    obtain ⟨e, he, i, hi⟩ := cover a.val a.property
    by_cases hf : e ∈ F
    · obtain ⟨v, hv, j, hj⟩ := grouped e hf
      exact ⟨v, Finset.mem_union_right _ hv, j+i, by
        rw [Function.iterate_add_apply, hi, hj]⟩
    · exact ⟨e, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he,hf⟩), i, hi⟩
  choose label present j same using witness
  have count := Finset.card_le_card_of_injOn (s:=Finset.univ) (t:=(E \ F) ∪ T) label
    (fun a _ => present a) (by
      intro a _ b _ eq
      exact Subtype.ext (separate _ a.property _ b.property
        ⟨j a, j b, (same a).trans (eq.trans (same b).symm)⟩))
  have bound : S.card ≤ (E \ F).card + T.card := by
    simpa using count.trans (Finset.card_union_le (E \ F) T)
  have partition := Finset.card_sdiff_add_card_eq_card sub
  omega

/-- The grouped budget at a specified cut applies to every positive starting
representative below the cut. -/
theorem grouped_cut_budget (S F T : Finset ℕ) (c : ℕ)
    (sub : F ⊆ (Finset.range c).filter (fun n => c ≤ h n))
    (positive : ∀ a ∈ S, 0 < a) (early : ∀ a ∈ S, a < c)
    (grouped : ∀ e ∈ F, ∃ v ∈ T, ∃ j : ℕ, h^[j] e = v)
    (separate : ∀ a ∈ S, ∀ b ∈ S, Meets a b → a = b) :
    S.card + F.card ≤ ((Finset.range c).filter (fun n => c ≤ h n)).card + T.card := by
  apply grouped_crossing_budget S _ F T sub _ grouped separate
  intro a ha
  have ex : ∃ i : ℕ, c ≤ h^[i] a :=
    ⟨c, by have := iterate_bound (positive a ha) c; omega⟩
  have reached := Nat.find_spec ex
  generalize eq : Nat.find ex = j at reached
  cases j with
  | zero => exact (Nat.not_le_of_lt (early a ha) reached).elim
  | succ i =>
    have below := Nat.lt_of_not_ge (Nat.find_min ex (show i < Nat.find ex by omega))
    rw [Function.iterate_succ_apply'] at reached
    exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr below, reached⟩, i, rfl⟩

end Spiro
