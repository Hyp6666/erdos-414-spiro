import Spiro.Sparse

namespace Spiro

private theorem parity_before_square {s x : ℕ} (pos : 0 < x) (ns : ¬ IsSquare x)
    (skip : s^2 < h x) (i : ℕ) (cap : h^[i] x ≤ (s+1)^2) : (h^[i] x)%2 = x%2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at cap ⊢
    have lb := iterate_bound pos i
    have p : 0 < h^[i] x := by omega
    have inc := step_gt p
    have nonsq : ¬ IsSquare (h^[i] x) := by
      cases i with
      | zero => exact ns
      | succ j =>
        rw [Function.iterate_succ_apply]
        have q := iterate_bound (show 0 < h x from pos.trans (step_gt pos)) j
        apply square_gap (m:=s) (by omega)
        change h^[j] (h x) < (s+1)^2
        change h^[j] (h x) < h (h^[j] (h x)) at inc
        change h (h^[j] (h x)) ≤ (s+1)^2 at cap
        omega
    have parity := Nat.not_odd_iff_even.mp (fun h => nonsq ((odd_divisor_count_iff_square p).mp h))
    rw [Nat.even_iff] at parity
    rw [h,Nat.add_mod,parity, Nat.add_zero,Nat.mod_mod]
    exact ih (by omega)

private theorem three_divisors {x : ℕ} (big : 2 < x) (ev : 2 ∣ x) : 3 ≤ x.divisors.card := by
  have nz : x ≠ 0 := by omega
  have sub : ({1,2,x} : Finset ℕ) ⊆ x.divisors := by
    intro n hn
    simp only [Finset.mem_insert,Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl
    · exact Nat.one_mem_divisors.mpr nz
    · exact Nat.mem_divisors.mpr ⟨ev,nz⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _,nz⟩
  have := Finset.card_le_card sub
  simpa [show (1:ℕ) ≠ x by omega,show (2:ℕ) ≠ x by omega] using this

/-- At every even square s^2 (s>=4), the adjacent starts s^2-2 and s^2-1
have no common value up to and including the next square. -/
theorem disjoint_through_next_square {s : ℕ} (big : 4 ≤ s) (ev : Even s)
    {i j : ℕ} (meet : h^[i] (s^2-2) = h^[j] (s^2-1)) : (s+1)^2 < h^[i] (s^2-2) := by
  have base : s-1+1=s := by omega
  have gap : (s-1)^2+2 < s^2 := by nth_rw 2 [← base]; nlinarith
  have ns {x : ℕ} (lo : s^2-2 ≤ x) (hi : x < s^2) : ¬ IsSquare x := by
    apply square_gap (m:=s-1) (by omega)
    rwa [base]
  have size : 16 ≤ s^2 := Nat.pow_le_pow_left big 2
  have smod := Nat.even_iff.mp (ev.pow_of_ne_zero (by decide : 2 ≠ 0))
  have par : (s^2-2)%2 = 0 := by omega
  have op : (s^2-1)%2 = 1 := by omega
  have jump := three_divisors (x:=s^2-2) (by omega) (Nat.dvd_of_mod_eq_zero par)
  have d := Finset.card_le_card (show ({1,s^2-1} : Finset ℕ) ⊆ (s^2-1).divisors by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩)
  have jump' : 2 ≤ (s^2-1).divisors.card := by
    simpa [show (1:ℕ) ≠ s^2-1 by omega] using d
  by_contra! cap
  have left := parity_before_square (x:=s^2-2) (by omega) (ns le_rfl (by omega))
    (by unfold h; omega) i cap
  have right := parity_before_square (x:=s^2-1) (by omega) (ns (by omega) (by omega))
    (by unfold h; omega) j (meet ▸ cap)
  omega

/-- If every earlier start visits one even target by the next square, the two
nearest nonsquare odd sources cannot jump over this odd square. -/
theorem near_jumps_of_even_target {s z : ℕ} (large : 5 ≤ s) (odd : Odd s)
    (even : Even z) (cap : z ≤ (s+1)^2)
    (hits : ∀ x, 0 < x → x ≤ s^2 → ∃ i : ℕ, h^[i] x = z) :
    (s^2-2).divisors.card ≤ 2 ∧ (s^2-4).divisors.card ≤ 4 := by
  have prev : s-1+1 = s := by omega
  have gap : (s-1)^2+4 < s^2 := by nth_rw 2 [← prev]; nlinarith
  have par := Nat.odd_iff.mp (odd.pow (n := 2))
  have bound (d : ℕ) (choice : d = 2 ∨ d = 4) : (s^2-d).divisors.card ≤ d := by
    have pos : 0 < s^2-d := by omega
    have ns : ¬ IsSquare (s^2-d) := square_gap (m := s-1) (by omega) (by rw [prev]; omega)
    obtain ⟨i, hi⟩ := hits (s^2-d) pos (Nat.sub_le _ _)
    by_contra! long
    have skip : s^2 < h (s^2-d) := by unfold h; omega
    have keep := parity_before_square pos ns skip i (hi ▸ cap)
    rw [hi, Nat.even_iff.mp even] at keep
    omega
  exact ⟨bound 2 (Or.inl rfl), bound 4 (Or.inr rfl)⟩

/-- An even common target for the whole prefix, no later than the next
square, forces three simultaneous prime values at the preceding odd root. -/
theorem primes_of_even_target {s z : ℕ} (large : 5 ≤ s) (odd : Odd s)
    (even : Even z) (cap : z ≤ (s+1)^2)
    (hits : ∀ x, 0 < x → x ≤ s^2 → ∃ i : ℕ, h^[i] x = z) :
    (s^2-2).Prime ∧ (s-2).Prime ∧ (s+2).Prime := by
  obtain ⟨near, far⟩ := near_jumps_of_even_target large odd even cap hits
  have pair {n : ℕ} (hn : 1 < n) :
      2 ≤ n.divisors.card ∧ (n.divisors.card ≤ 2 → n.Prime) := by
    have sub : ({1,n} : Finset ℕ) ⊆ n.divisors := by
      intro d hd
      rcases Finset.mem_insert.mp hd with eq | mem
      · exact eq ▸ Nat.one_mem_divisors.mpr (by omega)
      · rw [Finset.mem_singleton.mp mem]
        exact Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩
    have size : ({1,n} : Finset ℕ).card = 2 := by simp [ne_of_lt hn]
    refine ⟨size ▸ Finset.card_le_card sub, ?_⟩
    intro small
    have eq := Finset.eq_of_subset_of_card_le sub (by omega)
    have mem := Nat.mem_divisors.mpr ⟨Nat.minFac_dvd n, show n ≠ 0 by omega⟩
    rw [← eq] at mem
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    rcases Finset.mem_insert.mp mem with one | last
    · exact (hp.ne_one one).elim
    · exact (Finset.mem_singleton.mp last) ▸ hp
  have left := pair (n := s-2) (by omega)
  have right := pair (n := s+2) (by omega)
  have os : Odd (s-2) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp odd; omega)
  have cop : (s-2).Coprime (s+2) := by
    rw [show s+2 = (s-2)+4 by omega, Nat.coprime_self_add_right]
    exact os.coprime_two_right.pow_right 2
  have back : s-2+2 = s := by omega
  have prod : (s-2)*(s+2)+4 = s^2 := by
    calc
      _ = (s-2)*(s-2+2+2)+4 := by rw [back]
      _ = (s-2+2)^2 := by ring
      _ = s^2 := by rw [back]
  rw [show s^2-4 = (s-2)*(s+2) by omega, cop.card_divisors_mul] at far
  have lo := Nat.mul_le_mul_left (s-2).divisors.card right.1
  have hi := Nat.mul_le_mul_right (s+2).divisors.card left.1
  have big : 25 ≤ s^2 := Nat.pow_le_pow_left large 2
  exact ⟨(pair (n := s^2-2) (by omega)).2 near, left.2 (by omega), right.2 (by omega)⟩

end Spiro
