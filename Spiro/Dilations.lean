import Spiro

namespace Spiro

/-- A single family of pairs of real forward orbits. -/
def DilationMeets (s : ℕ) : Prop := ∀ n : ℕ, 0 < n → Meets n (s*n)

private theorem power_two_step {n : ℕ} (odd : Odd n) (k : ℕ) :
    h (2^k*n) = 2^k*n + (k+1)*n.divisors.card := by
  have cp := odd.coprime_two_left.pow_left k
  simp [h, cp.card_divisors_mul, Nat.divisors_prime_pow Nat.prime_two]

private theorem cancel_twos {P : ℕ → Prop} (two : ∀ n, P (2*n) ↔ P n) (k n : ℕ) :
    P (2^k*n) ↔ P n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Nat.mul_assoc]
    exact (two _).trans ih

private theorem cancel_even_target {P : ℕ → Prop} (two : ∀ n, P (2*n) ↔ P n)
    {n d : ℕ} (small : d < n) (ev : Even (n+d)) (eq : P n ↔ P (n+d)) :
    ∃ b, 0 < b ∧ b < n ∧ (P n ↔ P b) := by
  obtain ⟨b,hb⟩ := ev
  have target : n+d = 2*b := by omega
  exact ⟨b, by omega, by omega, eq.trans (target ▸ two b)⟩

/-- The descent uses odd-source steps and even-target steps only. -/
private def DescentSteps (P : ℕ → Prop) : Prop :=
  ∀ n, 0 < n → (Odd n ∨ Even (h n)) → (P (h n) ↔ P n)

private theorem divisible_case {P : ℕ → Prop} (inv : DescentSteps P)
    (two : ∀ n, P (2*n) ↔ P n) (three : ∀ n, P (3*n) ↔ P n)
    {n c : ℕ} (hn : Odd n) (cop : Nat.Coprime 3 n) (hc : n.divisors.card = 3*c)
    (small : n.divisors.card < n) : ∃ b, 0 < b ∧ b < n ∧ (P n ↔ P b) := by
  have countPos := Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hn.pos.ne'⟩
  obtain ⟨v,u,ou,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show c ≠ 0 by omega)
  have expBound : v+1 ≤ 2^v := v.lt_two_pow_self
  by_cases ev : Even v
  · let d := (v+1)*(3*u)
    have le : d ≤ n.divisors.card := by
      rw [hc]
      calc
        _ ≤ 2^v*(3*u) := Nat.mul_le_mul_right _ expBound
        _ = _ := by ring
    have od : Odd d := (ev.add_odd odd_one).mul ((by decide : Odd (3:ℕ)).mul ou)
    apply cancel_even_target two (lt_of_le_of_lt le small) (hn.add_odd od)
    have jump : h (2^v*n) = 2^v*(n+d) := by rw [power_two_step hn, hc]; dsimp [d]; ring
    have parity : Even (h (2^v*n)) := jump ▸ (hn.add_odd od).mul_left _
    exact (cancel_twos two v n).symm.trans ((inv _ (Nat.mul_pos (by positivity) hn.pos) (Or.inr parity)).symm.trans
      (jump ▸ cancel_twos two v (n+d)))
  · let k := v+1
    let d := (v+2)*u
    have bound : v+2 ≤ 3*2^v := by omega
    have le : d ≤ n.divisors.card := by
      rw [hc]
      calc
        _ ≤ (3*2^v)*u := Nat.mul_le_mul_right _ bound
        _ = _ := by ring
    have ov := Nat.not_even_iff_odd.mp ev
    have od : Odd d := (ov.add_even (by decide : Even (2:ℕ))).mul ou
    apply cancel_even_target two (lt_of_le_of_lt le small) (hn.add_odd od)
    have count3 : (3*n).divisors.card = 2*n.divisors.card := by
      rw [cop.card_divisors_mul]; rfl
    have jump : h (2^k*(3*n)) = 2^k*(3*(n+d)) := by
      rw [power_two_step ((by decide : Odd (3:ℕ)).mul hn), count3, hc]
      dsimp [k,d]
      rw [pow_succ]
      ring
    have start := (cancel_twos two k (3*n)).trans (three n)
    have finish := (cancel_twos two k (3*(n+d))).trans (three (n+d))
    have parity : Even (h (2^k*(3*n))) := jump ▸ ((hn.add_odd od).mul_left 3).mul_left _
    exact start.symm.trans ((inv _ (Nat.mul_pos (by positivity) (by have := hn.pos; omega)) (Or.inr parity)).symm.trans
      (jump ▸ finish))

/-- Each positive vertex other than 1 connects to a smaller positive vertex
when its component label is unchanged under multiplication by 2 and 3. -/
private theorem dilation_descent {P : ℕ → Prop} (inv : DescentSteps P)
    (two : ∀ n, P (2*n) ↔ P n) (three : ∀ n, P (3*n) ↔ P n)
    {n : ℕ} (hn : 1 < n) : ∃ b, 0 < b ∧ b < n ∧ (P n ↔ P b) := by
  by_cases d2 : 2 ∣ n
  · obtain ⟨b,rfl⟩ := d2
    exact ⟨b, by omega, by omega, two b⟩
  by_cases d3 : 3 ∣ n
  · obtain ⟨b,rfl⟩ := d3
    exact ⟨b, by omega, by omega, three b⟩
  have odd : Odd n := Nat.not_even_iff_odd.mp (fun ev => d2 (even_iff_two_dvd.mp ev))
  have small := divisor_count_lt (a:=n) (by omega)
  by_cases dvd : 3 ∣ n.divisors.card
  · obtain ⟨c,hc⟩ := dvd
    exact divisible_case inv two three odd ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr d3) hc small
  · by_cases first : 3 ∣ n+n.divisors.card
    · obtain ⟨b,hb⟩ := first
      have jump : h n = 3*b := hb
      exact ⟨b, by omega, by omega, (inv n (by omega) (Or.inl odd)).symm.trans (jump ▸ three b)⟩
    · have second : 3 ∣ 2*n+n.divisors.card := by
        have rn := Nat.mod_lt n (by decide : 0 < 3)
        have rd := Nat.mod_lt n.divisors.card (by decide : 0 < 3)
        rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod] at first
        rw [Nat.dvd_iff_mod_eq_zero] at d3 dvd
        rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod]
        interval_cases n % 3 <;> interval_cases n.divisors.card % 3 <;> simp_all
      obtain ⟨b,hb⟩ := second
      have jump : h (2^3*n) = 2^2*(3*b) := by
        rw [power_two_step odd, ← hb]; ring
      have finish := (cancel_twos two 2 (3*b)).trans (three b)
      have parity : Even (h (2^3*n)) := jump ▸ (by decide : Even (4:ℕ)).mul_right _
      exact ⟨b, by omega, by omega, (cancel_twos two 3 n).symm.trans
        ((inv _ (by omega) (Or.inr parity)).symm.trans (jump ▸ finish))⟩

private theorem reduce_to_one {P : ℕ → Prop} (inv : DescentSteps P)
    (two : ∀ n, P (2*n) ↔ P n) (three : ∀ n, P (3*n) ↔ P n)
    (n : ℕ) (pos : 0 < n) : P n ↔ P 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n=1
    · rw [one]
    · obtain ⟨b,hb,lt,eq⟩ := dilation_descent inv two three (show 1 < n by omega)
      exact eq.trans (ih b lt hb)

private theorem label_of_meets {P : ℕ → Prop} (inv : Invariant P) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (join : Meets a b) : P b ↔ P a := by
  obtain ⟨i,j,eq⟩ := join
  rw [← iterate_invariant inv hb j, ← eq, iterate_invariant inv ha i]

/-- A genuine edge at scale 2^k descends to an additive step on every
doubling-invariant orbit label. The shift keeps only the odd factor of the
divisor count of u when k is its two-adic valuation. -/
theorem compressed_step_of_doubling {P : ℕ → Prop} (inv : Invariant P)
    (two : ∀ n, P (2*n) ↔ P n) {u a k d : ℕ}
    (odd : Odd u) (count : u.divisors.card = 2^k*d) :
    P (2^a*u) ↔ P (2^a*u+(a+k+1)*d) := by
  have jump : h (2^k*(2^a*u)) = 2^k*(2^a*u+(a+k+1)*d) := by
    rw [← Nat.mul_assoc, ← pow_add, power_two_step odd, count, pow_add]
    ring
  have positive : 0 < 2^k*(2^a*u) :=
    Nat.mul_pos (by positivity) (Nat.mul_pos (by positivity) odd.pos)
  exact (cancel_twos two k _).symm.trans
    ((inv _ positive).symm.trans (jump ▸ cancel_twos two k _))

theorem conjecture_iff_two_and_three : Conjecture ↔ DilationMeets 2 ∧ DilationMeets 3 := by
  constructor
  · intro all
    exact ⟨fun n hn => all n _ hn (by omega), fun n hn => all n _ hn (by omega)⟩
  · rintro ⟨double,triple⟩
    apply conjecture_iff_invariants.mpr
    intro P inv
    have cancel {s : ℕ} (hs : 0 < s) (joins : DilationMeets s) (n : ℕ) : P (s*n) ↔ P n := by
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      · exact label_of_meets inv hn (Nat.mul_pos hs hn) (joins n hn)
    have reduce := reduce_to_one (fun n hn _ => inv n hn) (cancel (by decide) double)
      (cancel (by decide) triple)
    exact fun a b ha hb => (reduce a ha).trans (reduce b hb).symm

/-- Orbit tests only at even starting values. -/
def EvenDilationMeets (s : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → Even n → Meets n (s*n)

/-- Once an odd ray becomes even, doubling its initial value preserves its
component whenever doubling preserves every even component label. -/
theorem meets_double_of_even_visit (pairs : EvenDilationMeets 2) (i : ℕ)
    {a : ℕ} (pos : 0 < a) (visit : Even (h^[i] a)) : Meets a (2*a) := by
  induction i generalizing a with
  | zero => exact pairs a pos visit
  | succ i ih =>
    by_cases even : Even a
    · exact pairs a pos even
    · have odd := Nat.not_even_iff_odd.mp even
      obtain ⟨j,k,eq⟩ := ih (pos.trans (step_gt pos))
        (by simpa only [Function.iterate_succ_apply] using visit : Even (h^[i] (h a)))
      exact ⟨j+1,k+1, by simpa only [Function.iterate_succ_apply, double_step odd] using eq⟩

private theorem cancel_even_twos {P : ℕ → Prop} (two : ∀ n, Even n → (P (2*n) ↔ P n))
    {n : ℕ} (even : Even n) (k : ℕ) : P (2^k*n) ↔ P n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Nat.mul_assoc]
    exact (two _ (even.mul_left _)).trans ih

/-- Keeping one spare factor 2 in the compressed step makes both ends
even. This only requires dilation invariance at even arguments. -/
theorem even_compressed_step {P : ℕ → Prop} (inv : Invariant P)
    (two : ∀ n, Even n → (P (2*n) ↔ P n)) {a j u d : ℕ}
    (odd : Odd u) (en : Even (2^a*u)) (count : u.divisors.card = 2^(j+1)*d) :
    P (2^a*u) ↔ P (2^a*u+2*(a+j+1)*d) := by
  have dest : Even (2^a*u+2*(a+j+1)*d) :=
    en.add (((by decide : Even (2:ℕ)).mul_right _).mul_right _)
  have edge : h (2^j*(2^a*u)) = 2^j*(2^a*u+2*(a+j+1)*d) := by
    rw [← Nat.mul_assoc, ← pow_add, power_two_step odd, count, pow_add, pow_succ]
    ring
  have pos : 0 < 2^j*(2^a*u) :=
    Nat.mul_pos (by positivity) (Nat.mul_pos (by positivity) odd.pos)
  exact (cancel_even_twos two en j).symm.trans
    ((inv _ pos).symm.trans (edge ▸ cancel_even_twos two dest j))

/-- An odd-source step can instead be lifted intact between two even
representatives. Its cost on odd squares has finite mean. -/
theorem even_lift_odd_step {P : ℕ → Prop} (inv : Invariant P)
    (two : ∀ n, Even n → (P (2*n) ↔ P n)) {u : ℕ} (odd : Odd u) (r : ℕ) :
    P (2^r*(2*u)) ↔ P (2^r*(2*h u)) := by
  have edge : P (2*u) ↔ P (2*h u) := by
    rw [← double_step odd]
    exact (inv _ (Nat.mul_pos (by decide) odd.pos)).symm
  exact (cancel_even_twos two ((by decide : Even (2:ℕ)).mul_right u) r).trans
    (edge.trans (cancel_even_twos two ((by decide : Even (2:ℕ)).mul_right (h u)) r).symm)

def EvenCoalescence : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → Even a → Even b → Meets a b

theorem even_coalescence_iff_even_dilations :
    EvenCoalescence ↔ EvenDilationMeets 2 ∧ EvenDilationMeets 3 := by
  constructor
  · intro all
    exact ⟨fun n hn e => all n _ hn (by omega) e (e.mul_left _),
           fun n hn e => all n _ hn (by omega) e (e.mul_left _)⟩
  · rintro ⟨double,triple⟩ a b ha hb ea eb
    let P := fun n => Meets n b
    have inv : Invariant P := fun n _ => meets_step n b
    let Q := fun n => P (2*n)
    have cancel {s : ℕ} (hs : 0 < s) (joins : EvenDilationMeets s)
        {n : ℕ} (en : Even n) : P (s*n) ↔ P n := by
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      · exact label_of_meets inv hn (Nat.mul_pos hs hn) (joins n hn en)
    have steps : DescentSteps Q := by
      intro n hn good
      change P (2*h n) ↔ P (2*n)
      by_cases odd : Odd n
      · rw [← double_step odd]
        exact inv _ (by omega)
      · exact (cancel (by decide) double (good.resolve_left odd)).trans
            ((inv n hn).trans (cancel (by decide) double (Nat.not_odd_iff_even.mp odd)).symm)
    have lift {s : ℕ} (hs : 0 < s) (joins : EvenDilationMeets s) (n : ℕ) :
        Q (s*n) ↔ Q n := by
      change P (2*(s*n)) ↔ P (2*n)
      rw [show 2*(s*n) = s*(2*n) by ring]
      exact cancel hs joins (even_two_mul n)
    have reduce := reduce_to_one steps (lift (by decide) double) (lift (by decide) triple)
    obtain ⟨u,hu⟩ := even_iff_two_dvd.mp ea
    obtain ⟨v,hv⟩ := even_iff_two_dvd.mp eb
    have same := (reduce u (by omega)).trans (reduce v (by omega)).symm
    have pb : P b := ⟨0,0,rfl⟩
    change P (2*u) ↔ P (2*v) at same
    rw [← hu, ← hv] at same
    exact same.mpr pb

theorem conjecture_iff_square_hitting_and_even_dilations :
    Conjecture ↔ OddSquareHitting ∧ EvenDilationMeets 2 ∧ EvenDilationMeets 3 := by
  constructor
  · intro all
    exact ⟨(conjecture_iff_odd_squares_and_four.mp all).1,
      even_coalescence_iff_even_dilations.mp (fun a b ha hb _ _ => all a b ha hb)⟩
  · rintro ⟨hits,joins⟩
    apply conjecture_iff_odd_squares_and_four.mpr
    refine ⟨hits, fun a b ha hb da db => ?_⟩
    apply even_coalescence_iff_even_dilations.mpr joins a b ha hb
    · exact even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) da)
    · exact even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) db)

/-- The orbit of 1 visits multiples of four at unbounded indices. -/
def FourReturns : Prop := ∀ j : ℕ, ∃ i ≥ j, 4 ∣ h^[i] 1

private theorem four_returns_of_hitting (hits : OddSquareHitting) : FourReturns := by
  intro j
  have jpos := iterate_bound (n:=1) (by decide) j
  obtain ⟨k,hk⟩ := odd_square_hitting_iff_four_entry.mp hits (h^[j] 1) (by omega)
  exact ⟨k+j, by omega, by rwa [Function.iterate_add_apply]⟩

/-- An orbit coalescing with the double of a permanently odd orbit has an
explicit tail on which every term is 2 modulo 4. -/
theorem eventually_two_mod_four {r a : ℕ} (join : Meets r (2*a))
    (allOdd : ∀ i : ℕ, Odd (h^[i] a)) :
    ∃ j : ℕ, ∀ k : ℕ, h^[k+j] r % 4 = 2 := by
  obtain ⟨j,i,same⟩ := join
  refine ⟨j, fun k => ?_⟩
  rw [Function.iterate_add_apply, same, ← Function.iterate_add_apply,
    iterate_double_of_all_odd allOdd]
  obtain ⟨v,eq⟩ := allOdd (k+i)
  omega

/-- Once the even-start families merge, the remaining global obstruction can
be tested on one fixed reference orbit. -/
theorem conjecture_iff_even_dilations_and_reference :
    Conjecture ↔ (EvenDilationMeets 2 ∧ EvenDilationMeets 3) ∧ FourReturns := by
  constructor
  · intro hc
    obtain ⟨hits,joins⟩ := conjecture_iff_square_hitting_and_even_dilations.mp hc
    exact ⟨joins, four_returns_of_hitting hits⟩
  · rintro ⟨joins,returns⟩
    apply conjecture_iff_square_hitting_and_even_dilations.mpr
    refine ⟨?_,joins⟩
    intro a odd
    by_contra! avoid
    have evens := even_coalescence_iff_even_dilations.mpr joins
    have pair := evens 2 (2*a) (by decide) (Nat.mul_pos (by decide) odd.pos)
      (by decide) (even_two_mul a)
    have join : Meets 1 (2*a) := (meets_step 1 _).mp (show Meets (h 1) _ from
      (show h 1 = 2 by decide) ▸ pair)
    obtain ⟨j,tail⟩ := eventually_two_mod_four join ((odd_orbit_iff_avoids_squares odd).mpr avoid)
    obtain ⟨i,hi,di⟩ := returns j
    have eq : i-j+j = i := by omega
    have rem := tail (i-j)
    rw [eq] at rem
    omega

/-- Given even coalescence, any permanently odd orbit and its exact double
account for every positive starting value. The two representatives are disjoint. -/
theorem two_classes_of_odd_orbit (evenJoins : EvenCoalescence) {a : ℕ}
    (oa : ∀ i : ℕ, Odd (h^[i] a)) :
    ¬ Meets a (2*a) ∧ ∀ n : ℕ, 0 < n → Meets n a ∨ Meets n (2*a) := by
  refine ⟨disjoint_double_of_all_odd a oa, ?_⟩
  intro n hn
  have ha : 0 < a := (oa 0).pos
  by_cases hits : ∃ i : ℕ, Even (h^[i] n)
  · obtain ⟨i,ei⟩ := hits
    have grow := iterate_bound hn i
    obtain ⟨j,k,eq⟩ := evenJoins _ _ (by omega) (by omega) ei (even_two_mul a)
    exact Or.inr ⟨j+i,k,by rwa [Function.iterate_add_apply]⟩
  · have on_odd (i : ℕ) : Odd (h^[i] n) := Nat.not_even_iff_odd.mp (fun ei => hits ⟨i,ei⟩)
    obtain ⟨i,j,eq⟩ := evenJoins (2*n) (2*a) (by omega) (by omega) (even_two_mul n) (even_two_mul a)
    rw [iterate_double_of_all_odd on_odd, iterate_double_of_all_odd oa] at eq
    exact Or.inl ⟨i,j,by omega⟩

/-- An orbit avoiding multiples of four forever supplies the odd
counterexample on that very orbit, possibly after halving an even term. -/
theorem odd_witness_from_no_four {r : ℕ} (none : ∀ i : ℕ, ¬ 4 ∣ h^[i] r) :
    ∃ a : ℕ, (a = r ∨ ∃ i : ℕ, 2*a = h^[i] r) ∧
      (∀ j : ℕ, Odd (h^[j] a)) ∧ ¬ Meets a (2*a) := by
  by_cases hits : ∃ i : ℕ, Even (h^[i] r)
  · obtain ⟨i,ei⟩ := hits
    obtain ⟨a,eq⟩ := even_iff_two_dvd.mp ei
    have track (k : ℕ) : h^[k+i] r = 2*h^[k] a ∧ Odd (h^[k] a) := by
      induction k with
      | zero =>
        have no := none i
        refine ⟨by simpa using eq, ?_⟩
        change Odd a
        rw [Nat.odd_iff]
        omega
      | succ k ih =>
        have iden : h^[k+1+i] r = 2*h^[k+1] a := by
          rw [show k+1+i = (k+i)+1 by omega, Function.iterate_succ_apply', ih.1,
            double_step ih.2, Function.iterate_succ_apply']
        refine ⟨iden, ?_⟩
        have no := none (k+1+i)
        rw [Nat.odd_iff]
        omega
    have oa : ∀ k : ℕ, Odd (h^[k] a) := fun k => (track k).2
    exact ⟨a, Or.inr ⟨i,eq.symm⟩, oa, disjoint_double_of_all_odd a oa⟩
  · have oa : ∀ i : ℕ, Odd (h^[i] r) := fun i => Nat.not_even_iff_odd.mp (fun e => hits ⟨i,e⟩)
    exact ⟨r, Or.inl rfl, oa, disjoint_double_of_all_odd r oa⟩

/-- A last return of the reference orbit would yield a counterexample by
taking one of its terms or half of one, with square avoidance for every iterate. -/
theorem counterexample_pair_of_last_return (last : ¬ FourReturns) :
    ∃ j a : ℕ, (a = h^[j] 1 ∨ 2*a = h^[j] 1) ∧ Odd a ∧
      (∀ k : ℕ, ¬ IsSquare (h^[k] a)) ∧ ¬ Meets a (2*a) := by
  unfold FourReturns at last
  push_neg at last
  obtain ⟨cut,none⟩ := last
  have tail (i : ℕ) : ¬ 4 ∣ h^[i] (h^[cut] 1) := by
    rw [← Function.iterate_add_apply]
    exact none _ (by omega)
  obtain ⟨a,pos,oddAt,separate⟩ := odd_witness_from_no_four tail
  have odd : Odd a := oddAt 0
  have avoids := (odd_orbit_iff_avoids_squares odd).mp oddAt
  rcases pos with first | ⟨i,half⟩
  · exact ⟨cut,a,Or.inl first,odd,avoids,separate⟩
  · exact ⟨i+cut,a,Or.inr (by rwa [Function.iterate_add_apply]),odd,avoids,separate⟩

end Spiro

namespace Spiro.SquareScaling

/-- The ratio between scaling a proposed increment by c² and scaling the
actual divisor count of its source. -/
def efficiency (n c : ℕ) : ℚ :=
  (c : ℚ)^2 * n.divisors.card / (c^2*n).divisors.card

private theorem count_pos {n : ℕ} (hn : 0 < n) : 0 < n.divisors.card :=
  Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩

/-- Corrections supported on disjoint primes multiply, even when both
correction factors share primes with the source. -/
theorem efficiency_mul {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (ab : a.Coprime b) : efficiency n (a*b) = efficiency n a * efficiency n b := by
  have cop := (ab.pow_left 2).pow_right 2
  have counts := (ArithmeticFunction.isMultiplicative_sigma (k := 0)).lcm_apply_mul_gcd_apply
    (x := n*a^2) (y := n*b^2)
  rw [Nat.lcm_mul_left, Nat.gcd_mul_left, cop.lcm_eq_mul, cop.gcd_eq_one, mul_one] at counts
  simp only [ArithmeticFunction.sigma_zero_apply] at counts
  have norm : n*(a^2*b^2) = (a*b)^2*n := by ring
  rw [norm, Nat.mul_comm n (a^2), Nat.mul_comm n (b^2)] at counts
  have den (c : ℕ) (hc : 0 < c) : ((c^2*n).divisors.card : ℚ) ≠ 0 := by
    exact_mod_cast (count_pos (Nat.mul_pos (pow_pos hc 2) hn)).ne'
  have counts' : (((a*b)^2*n).divisors.card : ℚ) * n.divisors.card =
      (a^2*n).divisors.card * (b^2*n).divisors.card := by exact_mod_cast counts
  unfold efficiency
  push_cast
  field_simp [den a ha, den b hb, den (a*b) (Nat.mul_pos ha hb)]
  linear_combination -(a : ℚ)^2*(b : ℚ)^2*n.divisors.card*counts'

theorem efficiency_prod {ι : Type*} (f : ι → ℕ) (A : Finset ι) {n : ℕ} (hn : 0 < n)
    (pos : ∀ i ∈ A, 0 < f i)
    (cop : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (f i).Coprime (f j)) :
    efficiency n (∏ i ∈ A, f i) = ∏ i ∈ A, efficiency n (f i) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    have hq : (n.divisors.card : ℚ) ≠ 0 := by exact_mod_cast (count_pos hn).ne'
    simpa only [Finset.prod_empty, efficiency, Nat.cast_one, one_pow, one_mul] using div_self hq
  | @insert i A hi ih =>
    have tail (j) (hj : j ∈ A) := Finset.mem_insert_of_mem (b := i) hj
    have pi := pos i (Finset.mem_insert_self i A)
    have pa := fun j hj => pos j (tail j hj)
    have c : (f i).Coprime (∏ j ∈ A, f j) :=
      Nat.coprime_prod_right_iff.mpr fun j hj =>
        cop i (Finset.mem_insert_self i A) j (tail j hj) (fun h => hi (h ▸ hj))
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      efficiency_mul pi (Finset.prod_pos pa) hn c, ih pa]
    exact fun j hj k hk => cop j (tail j hj) k (tail k hk)

/-- A single product of chosen square multipliers realizes an edge after
each active correction doubles precisely one local efficiency. Applied with
the same f to every source, the root may use the empty active set. -/
theorem scaled_edge_of_choices {ι : Type*} [DecidableEq ι]
    (f : ι → ℕ) (base : ι → ℚ) (A active : Finset ι) {n d : ℕ}
    (hn : 0 < n) (sub : active ⊆ A) (pos : ∀ i ∈ A, 0 < f i)
    (cop : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (f i).Coprime (f j))
    (gains : ∀ i ∈ A, efficiency n (f i) = base i * (if i ∈ active then 2 else 1))
    (step : (n.divisors.card : ℚ) = d * (∏ i ∈ A, base i) * 2^active.card) :
    h ((∏ i ∈ A, f i)^2*n) = (∏ i ∈ A, f i)^2*(n+d) := by
  classical
  let c := ∏ i ∈ A, f i
  have hc : 0 < c := Finset.prod_pos pos
  have marked : (∏ i ∈ A, (if i ∈ active then 2 else 1 : ℚ)) = 2^active.card := by
    rw [← Finset.prod_filter]
    simp [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr sub]
  have total := efficiency_prod f A hn pos cop
  rw [Finset.prod_congr rfl gains, Finset.prod_mul_distrib, marked] at total
  change efficiency n c = _ at total
  have den : ((c^2*n).divisors.card : ℚ) ≠ 0 := by
    exact_mod_cast (count_pos (Nat.mul_pos (pow_pos hc 2) hn)).ne'
  have num : (n.divisors.card : ℚ) ≠ 0 := by exact_mod_cast (count_pos hn).ne'
  have eq := (div_eq_iff den).mp total
  have hq : ((c^2*n).divisors.card : ℚ) = (c : ℚ)^2*d := by
    apply mul_right_cancel₀ num
    calc
      ((c^2*n).divisors.card : ℚ)*n.divisors.card =
          d*((∏ i ∈ A, base i)*2^active.card*(c^2*n).divisors.card) := by rw [step]; ring
      _ = _ := by rw [← eq]; ring
  have actual : (c^2*n).divisors.card = c^2*d := by exact_mod_cast hq
  change c^2*n+(c^2*n).divisors.card = c^2*(n+d)
  rw [actual, Nat.mul_add]

end Spiro.SquareScaling
