import Spiro.Moments

namespace Spiro

theorem link_label {P : ℕ → Prop} (inv : Invariant P) {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (join : Meets x y) : P x ↔ P y := by
  obtain ⟨i,j,eq⟩ := join
  rw [← iterate_invariant inv hx i,eq,iterate_invariant inv hy j]

theorem somewhere_changes {P : ℕ → Prop} {x y : ℕ} (le : x ≤ y)
    (diff : ¬ (P x ↔ P y)) : ∃ d, x ≤ d ∧ d < y ∧ ¬ (P d ↔ P (d+1)) := by
  by_contra! same
  have chain (k : ℕ) (top : x+k ≤ y) : P x ↔ P (x+k) := by
    induction k with
    | zero => simp
    | succ k ih => exact (ih (by omega)).trans (same (x+k) (by omega) (by omega))
  exact diff (by simpa [Nat.add_sub_of_le le] using chain (y-x) (by omega))

theorem next_disjoint_adjacent {d : ℕ} (pos : 0 < d) (apart : ¬ Meets d (d+1)) :
    ∃ e : ℕ, d < e ∧ e < h d ∧ ¬ Meets e (e+1) := by
  let P := fun n => Meets n d
  have inv : Invariant P := fun n _ => meets_step n d
  have atEnd : P (h d) := (inv d pos).mpr ⟨0,0,rfl⟩
  have atStart : ¬ P (d+1) := by
    rintro ⟨i,j,eq⟩
    exact apart ⟨j,i,eq.symm⟩
  obtain ⟨e,lo,hi,diff⟩ := somewhere_changes (P:=P) (step_gt pos)
    (fun eq => atStart (eq.mpr atEnd))
  exact ⟨e,lo,hi,fun join => diff (link_label inv (by omega) (by omega) join)⟩

/-- An increasing path can pay for its distance using its visited sources. -/
theorem distance_by_steps {P : ℕ → Prop} (w : ℕ → ℕ) {N d : ℕ}
    (advance : ∀ x, 0 < x → P x → ∃ y, x < y ∧ y ≤ x+w x ∧ P y)
    (F : Finset ℕ) (pos : 0 < d) (here : P d)
    (covered : ∀ n, 0 < n → n < N → P n → n ∈ F) :
    N ≤ d + ∑ n ∈ (Finset.Ico d N ∩ F), w n := by
  generalize eq : N-d = k
  induction k using Nat.strong_induction_on generalizing d with
  | h k ih =>
    by_cases lt : d < N
    · have mem := covered d pos lt here
      obtain ⟨e,de,eh,bad⟩ := advance d pos here
      have rec := ih (N-e) (by omega) (by omega : 0 < e) bad rfl
      have sub : insert d (Finset.Ico e N ∩ F) ⊆ Finset.Ico d N ∩ F := by
        intro n hn
        rcases Finset.mem_insert.mp hn with rfl | hin
        · exact Finset.mem_inter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl,lt⟩,mem⟩
        · obtain ⟨r,yes⟩ := Finset.mem_inter.mp hin
          obtain ⟨l,h⟩ := Finset.mem_Ico.mp r
          exact Finset.mem_inter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,h⟩,yes⟩
      have outside : d ∉ Finset.Ico e N ∩ F := by simp [Nat.not_le_of_lt de]
      have weights := Finset.sum_le_sum_of_subset (f:=w) sub
      rw [Finset.sum_insert outside] at weights
      omega
    · omega

/-- Every gap between successive disjoint adjacencies can be paid for by the
left boundary's own divisor count, less one. -/
theorem boundary_weight_lower {N d : ℕ} (F : Finset ℕ) (pos : 0 < d)
    (apart : ¬ Meets d (d+1))
    (cert : ∀ n, 0 < n → n < N → n ∉ F → Meets n (n+1)) :
    N ≤ d + ∑ n ∈ (Finset.Ico d N ∩ F), (n.divisors.card-1) := by
  refine distance_by_steps (P:=fun x => ¬ Meets x (x+1)) _ ?_ F pos apart ?_
  · intro x xp bad
    obtain ⟨y,lo,hi,ybad⟩ := next_disjoint_adjacent xp bad
    change y < x+x.divisors.card at hi
    exact ⟨y,lo,by omega,ybad⟩
  · intro n np lt bad
    by_contra no
    exact bad (cert n np lt no)

/-- A certificate using only the jumps at the still unverified links. -/
theorem coalescence_of_boundary_weight (F : Finset ℕ) {N B a b : ℕ}
    (cert : ∀ n, 0 < n → n < N → n ∉ F → Meets n (n+1))
    (budget : B + ∑ n ∈ F, (n.divisors.card-1) ≤ N)
    (ha : 0 < a) (hb : 0 < b) (ab : a ≤ B) (bb : b ≤ B) : Meets a b := by
  let P := fun n => Meets n b
  have inv : Invariant P := fun n _ => meets_step n b
  have same (x y : ℕ) (hx : 0 < x) (xy : x ≤ y) (yb : y ≤ B) : P x ↔ P y := by
    by_contra no
    obtain ⟨d,lo,hi,diff⟩ := somewhere_changes xy no
    have bad : ¬ Meets d (d+1) := fun meet => diff (link_label inv (by omega) (by omega) meet)
    have lower := boundary_weight_lower F (by omega) bad cert
    have upper := Finset.sum_le_sum_of_subset (f:=fun n : ℕ => n.divisors.card-1)
      (show Finset.Ico d N ∩ F ⊆ F from Finset.inter_subset_right)
    dsimp only at upper
    omega
  have eq : P a ↔ P b := by
    rcases le_total a b with le | le
    · exact same a b ha le bb
    · exact (same b a hb le ab).symm
  exact eq.mpr ⟨0,0,rfl⟩

end Spiro
