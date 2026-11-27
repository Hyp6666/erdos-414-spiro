import Spiro

namespace Spiro

def jumpWeight (s : Finset ℕ) : ℕ := ∑ n ∈ s, n.divisors.card

def surplus (r : ℕ) : ℤ := (r : ℤ) - missingWeight (ancestors r) (r+1)

theorem mem_ancestors {a r : ℕ} :
    a ∈ ancestors r ↔ 0 < a ∧ ∃ i : ℕ, h^[i] a = r := by
  constructor
  · intro mem
    obtain ⟨inRange, times⟩ := Finset.mem_filter.mp mem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp times
    exact ⟨(Finset.mem_Icc.mp inRange).1, i, hi⟩
  · rintro ⟨ha, i, hi⟩
    have le := iterate_bound ha i
    rw [hi] at le
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha, by omega⟩,
      Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), hi⟩⟩

private theorem balance (r : ℕ) :
    missingWeight (ancestors r) (r+1) + jumpWeight (ancestors r) =
      jumpWeight (Finset.range (r+1)) := by
  have sub : ancestors r ⊆ Finset.range (r+1) := by
    intro n hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2)
  have outside : missingWeight (ancestors r) (r+1) =
      jumpWeight (Finset.range (r+1) \ ancestors r) := by
    unfold jumpWeight missingWeight
    have desc : Finset.range (r+1) \ ancestors r =
        (Finset.range (r+1)).filter (fun n => n ∉ ancestors r) := by ext n; simp
    rw [desc, Finset.sum_filter]
    simp
  rw [outside]
  exact Finset.sum_sdiff sub

/-- Starts newly captured at the successor, excluding that successor itself. -/
def sideAncestors (r : ℕ) : Finset ℕ :=
  ((ancestors (h r)).erase (h r)) \ ancestors r

theorem surplus_step {r : ℕ} (hr : 0 < r) :
    surplus (h r) - surplus r =
      (jumpWeight (sideAncestors r) : ℤ) + r.divisors.card -
      jumpWeight (Finset.Ico (r+1) (h r)) := by
  have grow := step_gt hr
  have sub : ancestors r ⊆ (ancestors (h r)).erase (h r) := by
    intro n mem
    obtain ⟨hn, i, hi⟩ := mem_ancestors.mp mem
    have le := iterate_bound hn i
    rw [hi] at le
    exact Finset.mem_erase.mpr ⟨by omega, mem_ancestors.mpr
      ⟨hn, i+1, by rw [Function.iterate_succ_apply', hi]⟩⟩
  have sides : jumpWeight (sideAncestors r) + jumpWeight (ancestors r) =
      jumpWeight ((ancestors (h r)).erase (h r)) := Finset.sum_sdiff sub
  have erase := Finset.sum_erase_add (ancestors (h r)) (fun n : ℕ => n.divisors.card)
    (mem_ancestors.mpr ⟨(by omega : 0 < h r), 0, rfl⟩)
  change jumpWeight _ + (h r).divisors.card = jumpWeight _ at erase
  have mid := Finset.sum_range_add_sum_Ico (fun n : ℕ => n.divisors.card)
    (show r+1 ≤ h r by omega)
  change jumpWeight _ + jumpWeight _ = jumpWeight _ at mid
  have tot : jumpWeight (Finset.range (h r+1)) =
      jumpWeight (Finset.range (h r)) + (h r).divisors.card := Finset.sum_range_succ _ _
  have br := balance r
  have bs := balance (h r)
  have step : h r = r + r.divisors.card := rfl
  unfold surplus
  omega

private theorem two_le_tau {n : ℕ} (hn : 1 < n) : 2 ≤ n.divisors.card := by
  have sub : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | h
    · exact Nat.one_mem_divisors.mpr (by omega)
    · obtain rfl := Finset.mem_singleton.mp h
      exact Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
  simpa [show 1 ≠ n by omega] using Finset.card_le_card sub

theorem surplus_no_side {r : ℕ} (hr : 1 < r) (alone : sideAncestors r = ∅) :
    surplus (h r) ≤ surplus r := by
  let gap := Finset.Ico (r+1) (h r)
  have bound : ∑ _ ∈ gap, 2 ≤ jumpWeight gap := by
    apply Finset.sum_le_sum
    intro n hn
    have := (Finset.mem_Ico.mp hn).1
    apply two_le_tau
    omega
  have size : gap.card = h r - (r+1) := Nat.card_Ico _ _
  simp only [Finset.sum_const, size, nsmul_eq_mul] at bound
  change (h r - (r+1)) * 2 ≤ jumpWeight gap at bound
  have eqn := surplus_step (r := r) (by omega)
  rw [alone, show jumpWeight ∅ = 0 by simp [jumpWeight]] at eqn
  change _ = _ - (jumpWeight gap : ℤ) at eqn
  have step : h r = r + r.divisors.card := rfl
  have dmin := two_le_tau hr
  have diff : h r - (r+1) + 1 = r.divisors.card := by omega
  have enough : r.divisors.card ≤ jumpWeight gap := by omega
  omega

end Spiro
