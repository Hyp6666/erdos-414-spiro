import Spiro.Synchronization
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.List.Prime

namespace Spiro.Certificate

/-- Binary modular exponentiation. The fuel is checked in the soundness lemma. -/
def residue (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % p
  | k+1, a, e =>
    if e = 0 then 1 % p else
    (residue p k (a*a%p) (e/2) * (if e%2=0 then 1 else a)) % p

theorem residue_eq (p k a e : ℕ) (bound : e < 2^k) : residue p k a e = a^e % p := by
  induction k generalizing a e with
  | zero =>
    have : e = 0 := by simpa using bound
    simp [this,residue]
  | succ k ih =>
    by_cases zero : e = 0
    · simp [zero,residue]
    rw [residue,if_neg zero,ih _ _ (by rw [pow_succ] at bound; omega)]
    have split : e = 2*(e/2) + e%2 := by omega
    have modpow : (a*a%p)^(e/2) % p = (a*a)^(e/2) % p := (Nat.pow_mod _ _ _).symm
    rw [Nat.mul_mod, modpow, ← Nat.mul_mod]
    conv_rhs => rw [split, pow_add, pow_mul, sq]
    by_cases even : e%2=0
    · simp [even]
    · have one : e%2=1 := by omega
      simp [one]

structure PrimeRow where
  p : ℕ
  base : ℕ
  factors : List ℕ
deriving Inhabited

def checkedPrime (rows : Array PrimeRow) (i : ℕ) : Bool :=
  let r := rows[i]!
  let p := r.p
  p == 2 || (decide (2 < p ∧ p < 2^65) &&
    (r.factors.map (fun j => (rows[j]!).p)).prod == p-1 &&
    residue p 65 r.base (p-1) == 1 &&
    r.factors.all (fun j => decide (j < i) &&
      residue p 65 r.base ((p-1)/(rows[j]!).p) != 1))

theorem prime_of_table {rows : Array PrimeRow}
    (checked : ∀ i < rows.size, checkedPrime rows i = true)
    (i : ℕ) (hi : i < rows.size) : (rows[i]!).p.Prime := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    let r := rows[i]!
    let p := r.p
    have ok := checked i hi
    simp only [checkedPrime,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
      decide_eq_true_eq,List.all_eq_true,bne_iff_ne] at ok
    rcases ok with two | ⟨⟨⟨⟨gt,lt⟩,prod⟩,fermat⟩,ord⟩
    · rw [two]; exact Nat.prime_two
    change 2 < p at gt
    change p < 2^65 at lt
    change p.Prime
    have criterion (e : ℕ) (he : e < 2^65) :
        (r.base : ZMod p)^e = 1 ↔ residue p 65 r.base e = 1 := by
      rw [residue_eq _ _ _ _ he, ← Nat.cast_pow]
      simpa [Nat.mod_eq_of_lt (show 1 < p from by omega)] using
        (ZMod.natCast_eq_natCast_iff' (r.base^e) 1 p)
    apply lucas_primality p (r.base : ZMod p) ((criterion _ (by omega)).mpr fermat)
    intro q prime divides
    rw [← prod] at divides
    obtain ⟨v,mem,dvd⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp prime)).mp divides
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    have pair := ord j hj
    have eq := (Nat.prime_dvd_prime_iff_eq prime (ih j pair.1 (by omega))).mp dvd
    subst q
    have le_exp : (rows[i]!).p - 1 < 2^65 := (show p-1 < 2^65 by omega)
    exact fun h => pair.2 ((criterion _ ((Nat.div_le_self _ _).trans_lt le_exp)).mp h)

abbrev Factors := List (ℕ × ℕ)

def factorValue (rows : Array PrimeRow) (fs : Factors) : ℕ :=
  (fs.map fun (i,e) => (rows[i]!).p^e).prod

def factorCount (fs : Factors) : ℕ := (fs.map (fun v => v.2+1)).prod

def checkedFactors (rows : Array PrimeRow) : Factors → Bool
  | [] => true
  | (i,e)::tail => decide (i < rows.size ∧ ((rows[i]!).p^e).Coprime (factorValue rows tail))
      && checkedFactors rows tail

theorem count_of_factors {rows : Array PrimeRow}
    (checked : ∀ i < rows.size, checkedPrime rows i = true)
    {fs : Factors} (valid : checkedFactors rows fs = true) :
    (factorValue rows fs).divisors.card = factorCount fs := by
  induction fs with
  | nil => simp [factorValue,factorCount]
  | cons v tail ih =>
    obtain ⟨i,e⟩ := v
    simp only [checkedFactors,Bool.and_eq_true,decide_eq_true_eq] at valid
    change (((rows[i]!).p^e) * factorValue rows tail).divisors.card = (e+1)*factorCount tail
    rw [valid.1.2.card_divisors_mul, ih valid.2,
      Nat.divisors_prime_pow (prime_of_table checked i valid.1.1) e]
    simp

structure StepRow where
  n : ℕ
  fs : Factors
  next : ℕ
deriving Inhabited

def checkedStep (primes : Array PrimeRow) (steps : Array StepRow) (z i : ℕ) : Bool :=
  let s := steps[i]!
  s.n == z || (decide (s.next < i) && checkedFactors primes s.fs &&
    factorValue primes s.fs == s.n && s.n + factorCount s.fs == (steps[s.next]!).n)

theorem hit_of_table {primes : Array PrimeRow} {steps : Array StepRow} {z : ℕ}
    (pc : ∀ i < primes.size, checkedPrime primes i = true)
    (sc : ∀ i < steps.size, checkedStep primes steps z i = true)
    (i : ℕ) (hi : i < steps.size) : ∃ j : ℕ, h^[j] (steps[i]!).n = z := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have ok := sc i hi
    simp only [checkedStep,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    rcases ok with done | ⟨⟨⟨hlt,fc⟩,value⟩,next⟩
    · exact ⟨0,done⟩
    have count := count_of_factors pc fc
    rw [value] at count
    obtain ⟨j,hj⟩ := ih _ hlt (by omega)
    exact ⟨j+1,by rwa [Function.iterate_succ_apply,h,count,next]⟩

/-- A checked edge preserves its label until it reaches the chosen target. -/
theorem color_before_hit {primes : Array PrimeRow} {steps : Array StepRow} {z : ℕ}
    (pos : 0 < z) (color : ℕ → Bool)
    (pc : ∀ i < primes.size, checkedPrime primes i = true)
    (sc : ∀ i < steps.size, checkedStep primes steps z i = true)
    (stable : ∀ i < steps.size, (steps[i]!).n = z ∨ (steps[(steps[i]!).next]!).n = z ∨
      color (steps[i]!).n = color (steps[(steps[i]!).next]!).n)
    (j i : ℕ) (hi : i < steps.size) (low : h^[j] (steps[i]!).n < z) :
    color (h^[j] (steps[i]!).n) = color (steps[i]!).n := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    have different : (steps[i]!).n ≠ z := by
      intro eq
      rw [eq] at low
      have := iterate_bound pos (j+1)
      omega
    have ok := sc i hi
    simp only [checkedStep,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hlt,fc⟩,value⟩,next⟩ := ok.resolve_left different
    have count := count_of_factors pc fc
    rw [value] at count
    have edge : h (steps[i]!).n = (steps[(steps[i]!).next]!).n := by rwa [h,count]
    rw [Function.iterate_succ_apply,edge] at low ⊢
    have diffNext : (steps[(steps[i]!).next]!).n ≠ z := by
      intro eq
      rw [eq] at low
      have := iterate_bound pos j
      omega
    exact (ih _ (by omega) low).trans (((stable i hi).resolve_left different).resolve_left diffNext).symm

end Spiro.Certificate
