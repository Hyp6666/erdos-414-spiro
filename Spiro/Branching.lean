import Spiro.Flow

namespace Spiro

/-- The prime values selected by the sieve give distinct direct predecessors.
The exponents encode their exact distances to the common target. -/
theorem branches_from_prime_values {ι : Type*} (I : Finset ι) (p q e : ι → ℕ) (Y : ℕ)
    (hp : ∀ i ∈ I, (p i).Prime) (hq : ∀ i ∈ I, (q i).Prime)
    (distinct : ∀ i ∈ I, p i ≠ q i) (offsets : Set.InjOn e I)
    (pattern : ∀ i ∈ I, p i ^ e i * q i + 2*(e i+1) = Y) :
    ∃ S : Finset ℕ, S.card = I.card ∧ ∀ n ∈ S, 0 < n ∧ h n = Y := by
  let f (i : ι) := p i ^ e i * q i
  have distance (i : ι) (hi : i ∈ I) : f i + 2*(e i+1) = Y := pattern i hi
  have inj : Set.InjOn f I := by
    intro i hi j hj same
    apply offsets hi hj
    have ai := distance i hi
    have aj := distance j hj
    omega
  refine ⟨I.image f, Finset.card_image_of_injOn inj, ?_⟩
  intro n hn
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
  have cp := ((Nat.coprime_primes (hp i hi) (hq i hi)).mpr (distinct i hi)).pow_left (e i)
  have primeCount : ((q i)^1).divisors.card = 2 := by
    rw [Nat.divisors_prime_pow (hq i hi) 1]; simp
  have count : (q i).divisors.card = 2 := by simpa using primeCount
  refine ⟨Nat.mul_pos (Nat.pow_pos (hp i hi).pos) (hq i hi).pos, ?_⟩
  calc
    h (f i) = f i + (e i+1)*2 := by simp [h,f,cp.card_divisors_mul,Nat.divisors_prime_pow (hp i hi),count]
    _ = Y := by rw [Nat.mul_comm (e i+1)]; exact distance i hi

/-- Every competing one-step predecessor lies in the newly captured branch. -/
theorem other_predecessor_is_side {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (distinct : q ≠ r) (same : h q = h r) : q ∈ sideAncestors r := by
  apply Finset.mem_sdiff.mpr
  constructor
  · exact Finset.mem_erase.mpr ⟨by have := step_gt hq; omega,
      mem_ancestors.mpr ⟨hq, 1, same⟩⟩
  · intro mem
    obtain ⟨_,i,eq⟩ := mem_ancestors.mp mem
    cases i with
    | zero => exact distinct eq
    | succ i =>
      rw [Function.iterate_succ_apply] at eq
      have pos : 0 < h q := lt_trans hq (step_gt hq)
      have le := iterate_bound pos i
      have grow := step_gt hr
      omega

theorem branch_weight_lower_bound (S : Finset ℕ) {r : ℕ} (hr : 0 < r)
    (incoming : ∀ n ∈ S, 0 < n ∧ h n = h r) :
    jumpWeight (S.erase r) ≤ jumpWeight (sideAncestors r) := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hne,mem⟩ := Finset.mem_erase.mp hn
    obtain ⟨hp,eq⟩ := incoming n mem
    exact other_predecessor_is_side hp hr hne eq
  · intros
    exact Nat.zero_le _

end Spiro
