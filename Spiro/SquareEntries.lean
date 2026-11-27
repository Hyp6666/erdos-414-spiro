import Spiro

namespace Spiro.SquareEntries

/-- A product of two distinct primes, each larger than five. -/
def E2 (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p ≠ q ∧ n = p*q

def L (t : ℕ) := 250*t+59
def M (t : ℕ) := 6750*t+1609
def R (t : ℕ) := 54*t+13

def Admissible : Prop := ∀ p : ℕ, p.Prime → ∃ t : ℕ, ¬ p ∣ L t * M t * R t

theorem admissible_forms : Admissible := by
  intro p hp
  by_cases h : p ∣ L 0 * M 0 * R 0
  · refine ⟨3, fun h' => ?_⟩
    have both := Nat.dvd_gcd h h'
    have one : Nat.gcd (L 0 * M 0 * R 0) (L 3 * M 3 * R 3) = 1 := by decide
    rw [one, Nat.dvd_one] at both
    exact hp.ne_one both
  · exact ⟨0, h⟩

/-- Goldston–Graham–Pintz–Yıldırım, in the specialization used here.
The analytic sieve is supplied by the published theorem. -/
def Sieve : Prop := Admissible → ∀ B : ℕ, ∃ t : ℕ, B < t ∧
    ((E2 (L t) ∧ E2 (M t)) ∨ (E2 (L t) ∧ E2 (R t)) ∨ (E2 (M t) ∧ E2 (R t)))

private theorem prime_tau {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  have eq : (p^1).divisors.card = 2 := by rw [Nat.divisors_prime_pow hp 1]; simp
  simpa using eq

private theorem tau {n : ℕ} (e : E2 n) : n.divisors.card = 4 := by
  obtain ⟨p,q,hp,hq,_,_,hne,rfl⟩ := e
  rw [((Nat.coprime_primes hp hq).mpr hne).card_divisors_mul, prime_tau hp, prime_tau hq]

private theorem cube_tau {a n : ℕ} (ha : a.Prime) (small : a ≤ 5) (e : E2 n) :
    (a^3*n).divisors.card = 16 := by
  have count := tau e
  obtain ⟨p,q,hp,hq,sp,sq,_,rfl⟩ := e
  have cp := (Nat.coprime_primes ha hp).mpr (show a ≠ p by omega)
  have cq := (Nat.coprime_primes ha hq).mpr (show a ≠ q by omega)
  rw [((cp.mul_right cq).pow_left 3).card_divisors_mul, count, Nat.divisors_prime_pow ha]
  simp

/-- An odd nonsquare that crosses to even in two steps, through an odd square. -/
def Entry (n s : ℕ) : Prop := Odd n ∧ ¬ IsSquare n ∧ Odd s ∧
    h n = s^2 ∧ Even (h (h n)) ∧ (n.divisors.card = 64 ∨ n.divisors.card = 256)

private theorem make_entry {y k : ℕ} (hy : Odd y) (hk : k = 8 ∨ k = 16)
    (count : y.divisors.card * (y+2*k).divisors.card = k^2) :
    Entry (y*(y+2*k)) (y+k) := by
  have hk' : Even k := by rcases hk with rfl | rfl <;> decide
  have hd : y.Coprime (2*k) := by
    rcases hk with rfl | rfl
    · exact hy.coprime_two_right.pow_right 4
    · exact hy.coprime_two_right.pow_right 5
  have cp : y.Coprime (y+2*k) := by simpa [Nat.add_comm] using Nat.coprime_add_self_right.mpr hd
  have nc := cp.card_divisors_mul.trans count
  have ns : (y*(y+2*k)).divisors.card = 64 ∨ (y*(y+2*k)).divisors.card = 256 := by
    rcases hk with rfl | rfl
    · exact Or.inl nc
    · exact Or.inr nc
  have yodd := hy.add_even (even_two_mul k)
  have so := hy.add_even hk'
  have pos := hy.pos
  have npos : 0 < y*(y+2*k) := Nat.mul_pos pos (by omega)
  have hit : h (y*(y+2*k)) = (y+k)^2 := by rw [h, nc]; ring
  refine ⟨hy.mul yodd, ?_, so, hit, ?_, ns⟩
  · intro sq
    obtain ⟨j,hj⟩ := (odd_divisor_count_iff_square npos).mpr sq
    rcases ns with h1 | h2 <;> omega
  · rw [hit, h]
    have square : IsSquare ((y+k)^2) := ⟨y+k, by simp [pow_two]⟩
    exact (so.pow).add_odd ((odd_divisor_count_iff_square (pow_pos (by omega) 2)).mpr square)

private theorem entry_at (t B : ℕ) (ht : B < 6750*t+1593)
    (cases : (E2 (L t) ∧ E2 (M t)) ∨ (E2 (L t) ∧ E2 (R t)) ∨ (E2 (M t) ∧ E2 (R t))) :
    ∃ n s : ℕ, B < n ∧ Entry n s := by
  let x := 6750*t+1593
  have xodd : Odd x := ⟨3375*t+796, by dsimp [x]; omega⟩
  have xlarge : B < x := by dsimp [x]; omega
  have large (a d : ℕ) (ha : B < a) : B < a * (a+d) := by
    exact lt_of_lt_of_le ha (Nat.le_mul_of_pos_right _ (by omega))
  have left (e : E2 (L t)) : x.divisors.card = 16 := by
    have eq : x = 3^3 * L t := by dsimp [x, L]; ring
    rw [eq]
    exact cube_tau (by decide) (by decide) e
  have mid (e : E2 (M t)) : (x+16).divisors.card = 4 := by
    have eq : x+16 = M t := rfl
    exact eq ▸ tau e
  have right (e : E2 (R t)) : (x+32).divisors.card = 16 := by
    have eq : x+32 = 5^3 * R t := by dsimp [x, R]; ring
    rw [eq]
    exact cube_tau (by decide) (by decide) e
  rcases cases with ⟨a,b⟩ | ⟨a,c⟩ | ⟨b,c⟩
  · refine ⟨_, _, large x 16 xlarge, make_entry (k:=8) xodd (Or.inl rfl) ?_⟩
    change x.divisors.card * (x+16).divisors.card = 64
    rw [left a, mid b]
  · refine ⟨_, _, large x 32 xlarge, make_entry (k:=16) xodd (Or.inr rfl) ?_⟩
    change x.divisors.card * (x+32).divisors.card = 256
    rw [left a, right c]
  · refine ⟨_, _, large (x+16) 16 (by omega), make_entry (k:=8)
        (xodd.add_even (by decide : Even 16)) (Or.inl rfl) ?_⟩
    change (x+16).divisors.card * (x+32).divisors.card = 64
    rw [mid b, right c]

theorem unbounded_entries (sieve : Sieve) (B : ℕ) :
    ∃ n s : ℕ, B < n ∧ Entry n s := by
  obtain ⟨t, ht, pairs⟩ := sieve admissible_forms B
  exact entry_at t B (by omega) pairs

set_option maxRecDepth 8192 in
theorem entry_example : Entry 228040137 15101 := by
  have a : (15093 : ℕ).divisors.card = 16 :=
    cube_tau (a:=3) (n:=559) (by decide) (by decide)
      ⟨13,43,by decide,by decide,by decide,by decide,by decide,rfl⟩
  have b : (15109 : ℕ).divisors.card = 4 :=
    tau (n:=15109) ⟨29,521,by decide,by decide,by decide,by decide,by decide,rfl⟩
  have count : (15093 : ℕ).divisors.card * (15109 : ℕ).divisors.card = 64 := by rw [a,b]
  have factorCount : (15093 : ℕ).divisors.card * (15093+2*8 : ℕ).divisors.card = 8^2 := by
    simpa only [Nat.reduceMul, Nat.reduceAdd, Nat.reducePow] using count
  have ex := make_entry (y:=15093) (k:=8) ⟨7546,rfl⟩ (Or.inl rfl) factorCount
  simpa only [Nat.reduceMul, Nat.reduceAdd] using ex

end Spiro.SquareEntries

namespace Spiro.SquareEntries

/-- Removing the part coprime to p leaves the exact gain on multiplying by
a square of a prime power; both sides are integer counts. -/
theorem prime_scale_gain {p t : ℕ} (hp : p.Prime) (cop : p.Coprime t)
    (e a : ℕ) :
    ((p^a)^2 * (p^e*t)).divisors.card * (e+1) =
       (p^e*t).divisors.card * (e+2*a+1) := by
  have factor : (p^a)^2 * (p^e*t) = p^(e+2*a)*t := by
    rw [← pow_mul, Nat.mul_comm a 2, add_comm e (2*a), pow_add]
    ac_rfl
  rw [factor,(cop.pow_left _).card_divisors_mul,(cop.pow_left e).card_divisors_mul,
    Nat.divisors_prime_pow hp, Nat.divisors_prime_pow hp]
  simp
  ring

/-- Telescoping the divisor gains over one block of distinct primes. -/
theorem block_gain (b t : ℕ) (hb : 0 < b) (ht : 0 < t) (k : ℕ) :
    ∏ j ∈ Finset.range k,
        (((t*b + 2*j + 2 : ℕ) : ℚ) / ((t*b + 2*j : ℕ) : ℚ)) =
      ((t*b + 2*k : ℕ) : ℚ) / ((t*b : ℕ) : ℚ) := by
  have pos : 0 < t*b := Nat.mul_pos ht hb
  induction k with
  | zero => simp [ht.ne', hb.ne']
  | succ k ih =>
    rw [Finset.prod_range_succ,ih]
    have den : ((t*b+2*k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show t*b+2*k ≠ 0 by omega)
    have den' : ((t*b : ℕ) : ℚ) ≠ 0 := by exact_mod_cast pos.ne'
    have eq : t*b+2*(k+1) = t*b+2*k+2 := by omega
    rw [eq]
    field_simp [den,den']
    ring

theorem finished_block_gain (b t : ℕ) (hb : 0 < b) (ht : 0 < t) :
    ∏ j ∈ Finset.range t,
        (((t*b + 2*j + 2 : ℕ) : ℚ) / ((t*b + 2*j : ℕ) : ℚ)) =
      ((b+2 : ℕ) : ℚ) / (b : ℚ) := by
  rw [block_gain b t hb ht]
  push_cast
  have ht' : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp
  ring

end Spiro.SquareEntries
