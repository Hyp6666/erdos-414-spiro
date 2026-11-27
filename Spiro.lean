import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.NumberTheory.ArithmeticFunction

namespace Spiro

def h (n : ℕ) : ℕ := n + n.divisors.card

def Meets (a b : ℕ) : Prop := ∃ i j : ℕ, h^[i] a = h^[j] b

/-- Spiro's question, with independent iteration counts on the two sides. -/
def Conjecture : Prop := ∀ a b : ℕ, 0 < a → 0 < b → Meets a b

def Invariant (P : ℕ → Prop) : Prop := ∀ n, 0 < n → (P (h n) ↔ P n)

theorem step_gt {n : ℕ} (hn : 0 < n) : n < h n := by
  have hcard := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩
  unfold h
  omega

theorem iterate_bound {n : ℕ} (hn : 0 < n) (i : ℕ) : n + i ≤ h^[i] n := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := step_gt (n := h^[i] n) (by omega)
    omega

theorem iterate_invariant {P : ℕ → Prop} (inv : Invariant P)
    {n : ℕ} (hn : 0 < n) (i : ℕ) : P (h^[i] n) ↔ P n := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := iterate_bound hn i
    exact (inv _ (by omega)).trans ih

theorem meets_step (a b : ℕ) : Meets (h a) b ↔ Meets a b := by
  constructor
  · rintro ⟨i, j, hij⟩
    exact ⟨i + 1, j, hij⟩
  · rintro ⟨i, j, hij⟩
    cases i with
    | zero =>
      refine ⟨0, j + 1, ?_⟩
      rw [Function.iterate_succ_apply']
      exact congrArg h hij
    | succ i => exact ⟨i, j, hij⟩

/-- An exact disproof criterion: two classes exist iff some invariant separates them. -/
theorem conjecture_iff_invariants :
    Conjecture ↔ ∀ P, Invariant P → ∀ a b, 0 < a → 0 < b → (P a ↔ P b) := by
  constructor
  · intro hc P inv a b ha hb
    obtain ⟨i, j, hij⟩ := hc a b ha hb
    rw [← iterate_invariant inv ha i, ← iterate_invariant inv hb j, hij]
  · intro homogeneous a b ha hb
    have same := homogeneous (fun n => Meets n b) (fun n _ => meets_step n b) a b ha hb
    exact same.mpr ⟨0, 0, rfl⟩

/-- Above any cutoff, the class of 1 has a one-step edge into each residue class. -/
theorem residue_edge (q : ℕ) (hq : 0 < q) (B r : ℕ) :
    ∃ x, B < x ∧ x ≡ 1 [MOD q] ∧ h x ≡ r [MOD q] := by
  obtain ⟨p, hp, hBp, hpmod⟩ := Nat.exists_prime_gt_modEq_one B hq.ne'
  let e := r + 3 * q - 2
  have he : 0 < e := by dsimp [e]; omega
  have hx : p ^ e ≡ 1 [MOD q] := by simpa using hpmod.pow e
  refine ⟨p ^ e, lt_of_lt_of_le hBp (Nat.le_self_pow he.ne' p), hx, ?_⟩
  have hcard : (p ^ e).divisors.card = e + 1 := by simp [Nat.divisors_prime_pow hp]
  calc
    h (p ^ e) = p ^ e + (e + 1) := by simp [h, hcard]
    _ ≡ 1 + (e + 1) [MOD q] := hx.add_right _
    _ = r + 3 * q := by dsimp [e]; omega
    _ ≡ r [MOD q] := by simp [Nat.ModEq, Nat.add_mod]

/-- Directed edges between canonical remainders with witnesses above B. -/
def ResidueStep (q B u v : ℕ) : Prop :=
  ∃ x, B < x ∧ x % q = u ∧ h x % q = v

private theorem amplified_edge {q : ℕ} (hq : 0 < q) (B : ℕ) {a : ℕ} (ha : 0 < a)
    (d : ℕ) (hd : 0 < d) :
    ResidueStep q B (a % q) ((a + a.divisors.card * d) % q) := by
  obtain ⟨p, hp, hlarge, hpmod⟩ := Nat.exists_prime_gt_modEq_one (a + B) hq.ne'
  let e := d + q - 1
  have he : 0 < e := by dsimp [e]; omega
  have heq : e + 1 = d + q := by dsimp [e]; omega
  have hpow : p ^ e ≡ 1 [MOD q] := by simpa using hpmod.pow e
  have hstart : a * p ^ e ≡ a [MOD q] := by simpa using hpow.mul_left a
  have hc : a.Coprime (p ^ e) :=
    hp.coprime_pow_of_not_dvd (fun hpa => by have := Nat.le_of_dvd ha hpa; omega)
  have hsize := Nat.le_self_pow he.ne' p
  have hprod : p ^ e ≤ a * p ^ e := by
    simpa using Nat.mul_le_mul_right (p ^ e) (show 1 ≤ a by omega)
  refine ⟨a * p ^ e, by omega, hstart, ?_⟩
  change h (a * p ^ e) ≡ a + a.divisors.card * d [MOD q]
  have hcount : (a * p ^ e).divisors.card = a.divisors.card * (d + q) := by
    rw [hc.card_divisors_mul, Nat.divisors_prime_pow hp]
    simp [heq]
  calc
    h (a * p ^ e) = a * p ^ e + a.divisors.card * (d + q) := by rw [h, hcount]
    _ ≡ a + a.divisors.card * (d + q) [MOD q] := hstart.add_right _
    _ ≡ a + a.divisors.card * d [MOD q] := by
      simp [Nat.mul_add, ← Nat.add_assoc, Nat.ModEq, Nat.add_mod]

/-- Multiplying by a prime power congruent to one preserves the source modulo
`s` and allows an arbitrary destination modulo `m` when the jump is a unit. -/
theorem edge_from_unit_jump {a s m : ℕ} (ha : 0 < a) (hs : 0 < s) (hm : 0 < m)
    (unit : a.divisors.card.Coprime m) (B v : ℕ) :
    ∃ x > B, x ≡ a [MOD s] ∧ h x ≡ v [MOD m] := by
  letI : NeZero m := ⟨hm.ne'⟩
  let D := a.divisors.card
  let t : ZMod m := (D : ZMod m)⁻¹ * ((v : ZMod m) - a)
  let d := t.val + m
  have ud : IsUnit (D : ZMod m) := (ZMod.isUnit_iff_coprime D m).mpr unit
  have hit : a + D*d ≡ v [MOD m] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have castd : (d : ZMod m) = t := by simp [d, ZMod.natCast_zmod_val]
    push_cast
    rw [castd]
    dsimp [t]
    rw [← mul_assoc, ZMod.mul_inv_of_unit _ ud, one_mul]
    ring
  obtain ⟨x,hx,src,dst⟩ := amplified_edge (Nat.mul_pos hs hm) B ha d (by dsimp [d]; omega)
  exact ⟨x,hx,Nat.ModEq.of_dvd (Nat.dvd_mul_right s m) src,
    (Nat.ModEq.of_dvd (Nat.dvd_mul_left m s) dst).trans hit⟩

theorem divisor_count_lt {a : ℕ} (ha : 2 < a) : a.divisors.card < a := by
  have ha' : 0 < a := by omega
  have sub : a.divisors ⊆ Finset.Icc 1 a := by
    intro k hk
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hk,
      Nat.le_of_dvd ha' (Nat.dvd_of_mem_divisors hk)⟩
  have gap : a - 1 ∉ a.divisors := by
    intro hm
    have divides := Nat.dvd_sub (Nat.dvd_of_mem_divisors hm) (dvd_refl (a - 1))
    rw [show a - (a - 1) = 1 by omega] at divides
    have := Nat.le_of_dvd (by decide : 0 < 1) divides
    omega
  have strict := (Finset.ssubset_iff_of_subset sub).mpr
    ⟨a - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, gap⟩
  simpa using Finset.card_lt_card strict

private theorem backward_edge {q : ℕ} (hq : 0 < q) (B : ℕ) {a : ℕ} (ha : 2 < a) :
    ResidueStep q B (a % q) ((a - a.divisors.card) % q) := by
  let D := a.divisors.card
  have hD : D < a := divisor_count_lt ha
  have hd : 0 < 2 * q - 1 := by omega
  have form : a + D * (2 * q - 1) = (a - D) + (D * 2) * q := by
    calc
      _ = (a - D) + D * ((2 * q - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ = _ := by rw [show 2 * q - 1 + 1 = 2 * q by omega, Nat.mul_assoc]
  have edge := amplified_edge hq B (a := a) (by omega) _ hd
  change ResidueStep q B (a % q) ((a + D * (2 * q - 1)) % q) at edge
  simpa [form, Nat.add_mod] using edge

/-- The projected graph is strongly connected, even after discarding any finite
prefix of witnesses. Different edges in this statement may have different lifts. -/
theorem projected_strongly_connected {q : ℕ} (hq : 0 < q) (B u v : ℕ) :
    Relation.ReflTransGen (ResidueStep q B) (u % q) (v % q) := by
  have toOne (a : ℕ) (ha : 0 < a) :
      Relation.ReflTransGen (ResidueStep q B) (a % q) (1 % q) := by
    induction a using Nat.strong_induction_on with
    | h a ih =>
      by_cases ha3 : 2 < a
      · have hD := divisor_count_lt ha3
        have hpos := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr ha.ne'⟩
        exact (ih (a - a.divisors.card) (by omega) (by omega)).head (backward_edge hq B ha3)
      · interval_cases a
        · exact .refl
        · have e₂ := amplified_edge hq B (a := 2) (by decide) 1 (by decide)
          have e₄ := backward_edge hq B (a := 4) (by decide)
          have c₂ : (2 : ℕ).divisors.card = 2 := by decide
          have c₄ : (4 : ℕ).divisors.card = 3 := by decide
          rw [c₂] at e₂
          rw [c₄] at e₄
          exact (Relation.ReflTransGen.single e₂).tail e₄
  have first := toOne (u + q) (by omega)
  rw [Nat.add_mod_right] at first
  obtain ⟨x, hx, hin, hout⟩ := residue_edge q hq B v
  exact first.tail ⟨x, hx, hin, hout⟩

/-- A union of classes closed under all sufficiently large actual steps
contains either every residue or none of them. -/
theorem no_proper_residue_trap {q : ℕ} (hq : 0 < q) (B : ℕ) (S : ℕ → Prop)
    (closed : ∀ x, B < x → S (x % q) → S (h x % q))
    (u v : ℕ) (hu : S (u % q)) : S (v % q) := by
  have transport {s t : ℕ} (hs : S s) (path : Relation.ReflTransGen (ResidueStep q B) s t) :
      S t := by
    induction path with
    | refl => exact hs
    | tail _ edge ih =>
      obtain ⟨x, hx, hin, hout⟩ := edge
      exact hout ▸ closed x hx (hin.symm ▸ ih)
  exact transport hu (projected_strongly_connected hq B u v)

/-- Tail periodicity is expressed by agreement at congruent inputs above B. -/
theorem eventually_periodic_invariant_constant {P : ℕ → Prop} (inv : Invariant P)
    {q B : ℕ} (hq : 0 < q)
    (periodic : ∀ a b, B ≤ a → B ≤ b → a ≡ b [MOD q] → (P a ↔ P b))
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : P a ↔ P b := by
  let u := h^[B] a
  let v := h^[B] b
  have hu : B ≤ u := by have := iterate_bound ha B; dsimp [u]; omega
  have hv : B ≤ v := by have := iterate_bound hb B; dsimp [v]; omega
  obtain ⟨x, hBx, hx, hxu⟩ := residue_edge q hq B u
  obtain ⟨y, hBy, hy, hyv⟩ := residue_edge q hq B v
  have hxpos : 0 < x := by omega
  have hypos : 0 < y := by omega
  have hxs := step_gt hxpos
  have hys := step_gt hypos
  calc
    P a ↔ P u := (iterate_invariant inv ha B).symm
    _ ↔ P (h x) := (periodic _ _ (by omega) hu hxu).symm
    _ ↔ P x := inv x hxpos
    _ ↔ P y := periodic _ _ hBx.le hBy.le (hx.trans hy.symm)
    _ ↔ P (h y) := (inv y hypos).symm
    _ ↔ P v := periodic _ _ (by omega) hv hyv
    _ ↔ P b := iterate_invariant inv hb B

/-- At a positive integer divisor parity detects squares. -/
theorem odd_divisor_count_iff_square {n : ℕ} (hn : 0 < n) :
    Odd n.divisors.card ↔ IsSquare n := by
  have parity (T : Finset ℕ) (f : ℕ → ℕ) :
      Odd (T.prod f) ↔ ∀ p ∈ T, Odd (f p) := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert a t hat ih => simp [Finset.prod_insert hat, Nat.odd_mul, ih]
  rw [Nat.card_divisors hn.ne', parity]
  constructor
  · intro he
    refine ⟨n.primeFactors.prod (fun p => p ^ (n.factorization p / 2)), ?_⟩
    calc
      n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := (Nat.factorization_prod_pow_eq_self hn.ne').symm
      _ = _ := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro p hp
        rw [← pow_add]
        have hh := he p hp
        rw [Nat.odd_iff] at hh
        congr 1
        omega
  · rintro ⟨s, rfl⟩ p _
    have hs : s ≠ 0 := by intro hz; simp [hz] at hn
    exact ⟨s.factorization p, by simp [Nat.factorization_mul hs hs, two_mul]⟩

theorem odd_orbit_iff_avoids_squares {a : ℕ} (ha : Odd a) :
    (∀ i : ℕ, Odd (h^[i] a)) ↔ ∀ i : ℕ, ¬ IsSquare (h^[i] a) := by
  have apos : 0 < a := by obtain ⟨k, hk⟩ := ha; omega
  have pos (i : ℕ) : 0 < h^[i] a := by have := iterate_bound apos i; omega
  constructor
  · intro allOdd i sqr
    have evenStep := (allOdd i).add_odd ((odd_divisor_count_iff_square (pos i)).mpr sqr)
    have next := allOdd (i + 1)
    rw [Function.iterate_succ_apply'] at next
    exact (Nat.not_odd_iff_even.mpr evenStep) next
  · intro avoids i
    induction i with
    | zero => exact ha
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have ev := Nat.not_odd_iff_even.mp (fun o => avoids i ((odd_divisor_count_iff_square (pos i)).mp o))
      exact ev.odd_add ih

theorem double_step {x : ℕ} (hx : Odd x) : h (2 * x) = 2 * h x := by
  have cop := Nat.coprime_two_left.mpr hx
  simp only [h, cop.card_divisors_mul, show (2 : ℕ).divisors.card = 2 by decide, Nat.mul_add]

theorem iterate_double_of_all_odd {a : ℕ} (oddOrbit : ∀ i : ℕ, Odd (h^[i] a))
    (i : ℕ) : h^[i] (2*a) = 2*h^[i] a := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact double_step (oddOrbit i)

/-- If an odd orbit stays odd forever, doubling produces a disjoint even orbit. -/
theorem disjoint_double_of_all_odd (a : ℕ) (oddOrbit : ∀ i : ℕ, Odd (h^[i] a)) :
    ¬ Meets a (2 * a) := by
  rintro ⟨i, j, hij⟩
  obtain ⟨k, hk⟩ := oddOrbit i
  rw [iterate_double_of_all_odd oddOrbit] at hij
  omega

theorem counterexample_of_all_odd {a : ℕ} (ha : 0 < a) (oddOrbit : ∀ i : ℕ, Odd (h^[i] a)) :
    ¬ Conjecture := fun hc => disjoint_double_of_all_odd a oddOrbit (hc a (2 * a) ha (by omega))

/-- Every odd starting value encounters a square on its actual orbit. -/
def OddSquareHitting : Prop := ∀ a : ℕ, Odd a → ∃ i : ℕ, IsSquare (h^[i] a)

theorem counterexample_of_square_avoidance {a : ℕ} (odd : Odd a)
    (avoids : ∀ i : ℕ, ¬ IsSquare (h^[i] a)) : ¬ Conjecture := by
  have ha : 0 < a := by obtain ⟨k, hk⟩ := odd; omega
  exact counterexample_of_all_odd ha ((odd_orbit_iff_avoids_squares odd).mpr avoids)

private theorem square_hitting_iff_even_entry :
    OddSquareHitting ↔ ∀ a : ℕ, Odd a → ∃ i : ℕ, Even (h^[i] a) := by
  constructor
  · intro hit a odd
    by_contra! hn
    have allOdd (i : ℕ) := Nat.not_even_iff_odd.mp (hn i)
    obtain ⟨i, sqr⟩ := hit a odd
    exact ((odd_orbit_iff_avoids_squares odd).mp allOdd i) sqr
  · intro entry a odd
    by_contra! hn
    obtain ⟨i, ev⟩ := entry a odd
    exact (Nat.not_odd_iff_even.mpr ev) ((odd_orbit_iff_avoids_squares odd).mpr hn i)

/-- An even input reaches a multiple of four when odd orbits can exit odd parity.
Only the odd part of a number congruent to two needs to be followed. -/
private theorem four_entry_of_even (escape : ∀ a : ℕ, Odd a → ∃ i : ℕ, Even (h^[i] a))
    {b : ℕ} (eb : Even b) : ∃ i : ℕ, 4 ∣ h^[i] b := by
  obtain ⟨m, hm⟩ := eb
  have hb : b = 2 * m := by omega
  by_cases em : Even m
  · obtain ⟨k, hk⟩ := em
    exact ⟨0, k, by change b = 4 * k; omega⟩
  · classical
    have ex := escape m (Nat.not_even_iff_odd.mp em)
    let j := Nat.find ex
    have twice (i : ℕ) (hi : i ≤ j) : h^[i] b = 2 * h^[i] m := by
      induction i with
      | zero => exact hb
      | succ i ih =>
        have oi : Odd (h^[i] m) := Nat.not_even_iff_odd.mp (Nat.find_min ex (by change i < j; omega))
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega), double_step oi]
    obtain ⟨k, hk⟩ := Nat.find_spec ex
    refine ⟨j, k, ?_⟩
    rw [twice j le_rfl]
    change h^[j] m = k + k at hk
    omega

theorem odd_square_hitting_iff_four_entry :
    OddSquareHitting ↔ ∀ a : ℕ, 0 < a → ∃ i : ℕ, 4 ∣ h^[i] a := by
  rw [square_hitting_iff_even_entry]
  constructor
  · intro escape a _
    by_cases ea : Even a
    · exact four_entry_of_even escape ea
    · obtain ⟨i, ei⟩ := escape a (Nat.not_even_iff_odd.mp ea)
      obtain ⟨j, hj⟩ := four_entry_of_even escape ei
      exact ⟨j + i, by rwa [Function.iterate_add_apply]⟩
  · intro hit a odd
    have apos : 0 < a := by obtain ⟨k, hk⟩ := odd; omega
    obtain ⟨i, k, hk⟩ := hit a apos
    exact ⟨i, 2*k, by omega⟩

/-- Global coalescence reduced to odd square hitting and coalescence on positive
multiples of four. The latter meeting may occur at any integer. -/
theorem conjecture_iff_odd_squares_and_four :
    Conjecture ↔ OddSquareHitting ∧
      ∀ a b : ℕ, 0 < a → 0 < b → 4 ∣ a → 4 ∣ b → Meets a b := by
  constructor
  · intro hc
    refine ⟨?_, fun a b ha hb _ _ => hc a b ha hb⟩
    intro a odd
    by_contra! hn
    exact counterexample_of_square_avoidance odd hn hc
  · rintro ⟨escape, four⟩ a b ha hb
    have enter := odd_square_hitting_iff_four_entry.mp escape
    obtain ⟨i, hi⟩ := enter a ha
    obtain ⟨j, hj⟩ := enter b hb
    have ia := iterate_bound ha i
    have jb := iterate_bound hb j
    obtain ⟨k, l, hkl⟩ := four _ _ (by omega) (by omega) hi hj
    exact ⟨k + i, l + j, by simpa only [Function.iterate_add_apply] using hkl⟩

/-- Total jump length of the as-yet uncertified inputs below a cut. -/
def missingWeight (S : Finset ℕ) (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range N, if n ∈ S then 0 else n.divisors.card

/-- An orbit avoiding S covers the entire distance from its start to N by
distinct jumps whose starting values are counted in the missing weight. -/
theorem distance_le_missing_weight (S : Finset ℕ) (N : ℕ) {a : ℕ} (ha : 0 < a)
    (avoids : ∀ i : ℕ, h^[i] a ∉ S) : N ≤ a + missingWeight S N := by
  classical
  let x := fun i : ℕ => h^[i] a
  have advance (i : ℕ) : x (i+1) = x i + (x i).divisors.card :=
    Function.iterate_succ_apply' h i a
  have inc : StrictMono x := by
    apply strictMono_nat_of_lt_succ
    intro i
    have := iterate_bound ha i
    exact (step_gt (n := x i) (by dsimp [x]; omega)).trans_le (by rw [advance]; rfl)
  have cross : ∃ i, N ≤ x i := ⟨N, by dsimp [x]; have := iterate_bound ha N; omega⟩
  let j := Nat.find cross
  let points := (Finset.range j).image x
  have sub : points ⊆ Finset.range N := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (Nat.lt_of_not_ge (Nat.find_min cross (Finset.mem_range.mp hi)))
  let w := fun n : ℕ => if n ∈ S then 0 else n.divisors.card
  have total (k : ℕ) : a + ∑ i ∈ Finset.range k, w (x i) = x k := by
    induction k with
    | zero => simp [x]
    | succ k ih => rw [Finset.sum_range_succ, ← Nat.add_assoc, ih, advance]; simp [w, x, avoids]
  calc
    N ≤ x j := Nat.find_spec cross
    _ = a + ∑ i ∈ Finset.range j, w (x i) := (total j).symm
    _ = a + ∑ n ∈ points, w n := by
      rw [Finset.sum_image (fun i _ l _ eq => inc.injective eq)]
    _ ≤ a + missingWeight S N := Nat.add_le_add_left (Finset.sum_le_sum_of_subset sub) _

theorem hits_set_of_weight {S : Finset ℕ} {N a : ℕ} (ha : 0 < a)
    (budget : a + missingWeight S N < N) : ∃ i : ℕ, h^[i] a ∈ S := by
  by_contra! avoids
  exact (Nat.not_le_of_lt budget) (distance_le_missing_weight S N ha avoids)

/-- A finite set of certified starts can imply coalescence for a whole
prefix even if some starts below the cut have no individual certificate. -/
theorem certify_prefix_by_weight {S : Finset ℕ} {N B z : ℕ}
    (cert : ∀ n ∈ S, Meets n z) (budget : B + missingWeight S N < N)
    {a : ℕ} (ha : 0 < a) (hab : a ≤ B) : Meets a z := by
  by_contra fail
  have avoids (i : ℕ) : h^[i] a ∉ S := by
    intro mem
    exact fail ((iterate_invariant (P := fun n => Meets n z) (fun n _ => meets_step n z)
      ha i).mp (cert _ mem))
  have := distance_le_missing_weight S N ha avoids
  omega

/-- Positive ancestors of r reach it in at most r steps since h strictly increases. -/
def ancestors (r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 r).filter (fun n => r ∈ (Finset.range (r + 1)).image (fun i => h^[i] n))

theorem hits_vertex_of_ancestor_mass {a r : ℕ} (ha : 0 < a)
    (budget : a + missingWeight (ancestors r) (r+1) < r+1) :
    ∃ i : ℕ, h^[i] a = r := by
  obtain ⟨j, mem⟩ := hits_set_of_weight ha budget
  obtain ⟨i, _, hit⟩ := Finset.mem_image.mp (Finset.mem_filter.mp mem).2
  exact ⟨i + j, by rwa [Function.iterate_add_apply]⟩

/-- A sufficient arithmetic estimate for global coalescence. The witnessing
vertex r can depend on the requested prefix, but its ancestor set is fixed by h. -/
theorem conjecture_of_ancestor_mass
    (peaks : ∀ B : ℕ, ∃ r : ℕ, B + missingWeight (ancestors r) (r+1) < r+1) :
    Conjecture := by
  intro a b ha hb
  obtain ⟨r, hr⟩ := peaks (max a b)
  obtain ⟨i, hi⟩ := hits_vertex_of_ancestor_mass (r := r) ha (by omega)
  obtain ⟨j, hj⟩ := hits_vertex_of_ancestor_mass (r := r) hb (by omega)
  exact ⟨i, j, hi.trans hj.symm⟩

end Spiro
