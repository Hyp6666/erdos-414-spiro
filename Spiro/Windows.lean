import Spiro.Moments

namespace Spiro

/-- Cost of intervals of length L which a single jump can skip entirely. -/
def excessJump (N L : ℕ) : ℕ := ∑ n ∈ Finset.range N, (n.divisors.card - L)

private theorem first_crossing {a t : ℕ} (pos : 0 < a) (before : a < t) :
    ∃ i : ℕ, h^[i] a < t ∧ t ≤ h (h^[i] a) := by
  have ex : ∃ j : ℕ, t ≤ h^[j] a := ⟨t, by have := iterate_bound pos t; omega⟩
  have reached := Nat.find_spec ex
  generalize eq : Nat.find ex = j at reached
  cases j with
  | zero => exact False.elim ((Nat.not_le_of_lt before) reached)
  | succ i =>
    exact ⟨i,Nat.lt_of_not_ge (Nat.find_min ex (by omega)),by
      rwa [Function.iterate_succ_apply'] at reached⟩

/-- Every separated orbit pays for each cut from the jumps in the depth-j image.
The same jump can pay only once for each integer it crosses. -/
theorem deep_crossing_budget (S T : Finset ℕ) (j lo hi : ℕ)
    (positive : ∀ a ∈ S, 0 < a)
    (separate : ∀ a ∈ S, ∀ b ∈ S, Meets a b → a = b)
    (before : ∀ a ∈ S, ∀ t ∈ T, h^[j] a < t)
    (below : ∀ x < lo, ∀ t ∈ T, h x < t)
    (above : ∀ t ∈ T, t ≤ hi) :
    S.card * T.card ≤ ∑ x ∈ (Finset.Ico lo hi).filter
      (fun x => x ∈ (Finset.Icc 1 x).image (h^[j])), x.divisors.card := by
  classical
  let F := (Finset.Ico lo hi).filter (fun x => x ∈ (Finset.Icc 1 x).image (h^[j]))
  have crossing (a : S) (t : T) :=
    first_crossing (a:=h^[j] a.val) (t:=t.val)
      (lt_of_lt_of_le (Nat.add_pos_left (positive _ a.property) _) (iterate_bound (positive _ a.property) j))
      (before _ a.property _ t.property)
  choose k left right using crossing
  let x := fun (a : S) (t : T) => h^[k a t] (h^[j] a.val)
  have commute (a : S) (t : T) : x a t = h^[j] (h^[k a t] a.val) := by
    dsimp [x]
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
  have incl (a : S) (t : T) : x a t ∈ F := by
    have l : ¬ x a t < lo := fun err => Nat.not_lt_of_ge (right a t) (below _ err _ t.property)
    have p := iterate_bound (positive _ a.property) (k a t)
    have pp : 0 < h^[k a t] a.val := by have := positive _ a.property; omega
    have bound := iterate_bound pp j
    rw [← commute a t] at bound
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨Nat.le_of_not_lt l,(left a t).trans_le (above _ t.property)⟩,
      Finset.mem_image.mpr ⟨h^[k a t] a.val,Finset.mem_Icc.mpr ⟨pp,by omega⟩,(commute a t).symm⟩⟩
  let encode := fun z : S × T => Sigma.mk (β:=fun _ : ℕ => ℕ)
    (x z.1 z.2) (z.2.val - (x z.1 z.2 + 1))
  have count := Finset.card_le_card_of_injOn (s:=Finset.univ)
    (t:=F.sigma (fun n => Finset.range n.divisors.card)) encode (by
      rintro ⟨a,t⟩ _
      have l : x a t < t.val := left a t
      have r : t.val ≤ x a t + (x a t).divisors.card := right a t
      exact Finset.mem_sigma.mpr ⟨incl a t,Finset.mem_range.mpr (by dsimp [encode]; omega)⟩) (by
      rintro ⟨a,t⟩ _ ⟨b,u⟩ _ same
      have p := congrArg Sigma.fst same
      have d := congrArg (fun w : Σ _ : ℕ, ℕ => w.2) same
      change x a t = x b u at p
      change t.val - (x a t+1) = u.val - (x b u+1) at d
      have meet : Meets a.val b.val := ⟨k a t+j,k b u+j,by
        simpa only [Function.iterate_add_apply] using p⟩
      have ab := separate _ a.property _ b.property meet
      have lt₁ : x a t < t.val := left a t
      have lt₂ : x b u < u.val := left b u
      have tu : t.val = u.val := by omega
      exact Prod.ext (Subtype.ext ab) (Subtype.ext tu))
  simpa [F] using count

/-- The two sums which pay for a crossing. The score counts seeds first
meeting the marked seed at each generation with the prescribed weight. -/
noncomputable def crossingMoment (lo hi j : ℕ) (u : ℕ → ℝ) (K c m : ℝ) : ℝ :=
  let A := (Finset.Icc 1 hi).filter (fun a => h^[j] a ∈ Finset.Ico lo hi)
  let w (a : ℕ) : ℝ := ((h^[j] a).divisors.card : ℝ)
  let score (a : ℕ) := ∑ i ∈ Finset.range j, u i *
    (((synchronousFiber A a (i+1) \ synchronousFiber A a i).card : ℕ) : ℝ)
  (∑ a ∈ A, w a) / (1+K*c) + (∑ a ∈ A, w a * (score a-m)^2) / (m-c)^2

/-- A quadratic estimate on first synchronous meetings bounds the number of
asynchronous components represented before a family of cuts. -/
theorem crossing_budget_of_collision_moment (S T : Finset ℕ) (j lo hi : ℕ)
    (positive : ∀ a ∈ S, 0 < a)
    (separate : ∀ a ∈ S, ∀ b ∈ S, Meets a b → a = b)
    (before : ∀ a ∈ S, ∀ t ∈ T, h^[j] a < t)
    (below : ∀ x < lo, ∀ t ∈ T, h x < t)
    (above : ∀ t ∈ T, t ≤ hi)
    (u : ℕ → ℝ) {K c m : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hm : c < m)
    (fee : ∀ i, K * u i ≤ 1) :
    (S.card : ℝ) * (T.card : ℝ) ≤ crossingMoment lo hi j u K c m := by
  classical
  let A := (Finset.Icc 1 hi).filter (fun a => h^[j] a ∈ Finset.Ico lo hi)
  let w (x : ℕ) : ℝ := (x.divisors.card : ℝ)
  let score (a : ℕ) := ∑ i ∈ Finset.range j, u i *
    (((synchronousFiber A a (i+1) \ synchronousFiber A a i).card : ℕ) : ℝ)
  let F := (Finset.Ico lo hi).filter (fun x => x ∈ (Finset.Icc 1 x).image (h^[j]))
  have sub : F ⊆ A.image (h^[j]) := by
    intro x hx
    obtain ⟨within,anc⟩ := Finset.mem_filter.mp hx
    obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp anc
    have ax := Finset.mem_Icc.mp ha
    have xb := Finset.mem_Ico.mp within
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨ax.1,by omega⟩, eq ▸ within⟩,eq⟩
  calc
    _ ≤ ∑ x ∈ F, w x := by
      dsimp only [w,F]
      exact_mod_cast deep_crossing_budget S T j lo hi positive separate before below above
    _ ≤ ∑ x ∈ A.image (h^[j]), w x :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => Nat.cast_nonneg _)
    _ ≤ _ := image_weight_le_collision_moment A (h^[j]) w score hK hc hm
      (fun _ => Nat.cast_nonneg _) (fun a ha => first_meeting_score_le_fiber A ha u K fee j)

/-- Moments below the cost of two crossings on unbounded prefixes imply the
full Spiro conjecture, allowing different meeting times for the two starts. -/
theorem conjecture_of_collision_moments
    (cuts : ∀ B : ℕ, ∃ (T : Finset ℕ) (lo hi j : ℕ) (u : ℕ → ℝ) (K c m : ℝ),
      0 ≤ K ∧ 0 < c ∧ c < m ∧ (∀ i, K*u i ≤ 1) ∧
      (∀ a, 0 < a → a ≤ B → ∀ t ∈ T, h^[j] a < t) ∧
      (∀ x < lo, ∀ t ∈ T, h x < t) ∧ (∀ t ∈ T, t ≤ hi) ∧
      crossingMoment lo hi j u K c m < 2 * (T.card : ℝ)) :
    Conjecture := by
  intro a b ha hb
  by_contra disjoint
  classical
  have ne : a ≠ b := fun eq => disjoint ⟨0,0,eq⟩
  obtain ⟨T,lo,hi,j,u,K,c,m,hK,hc,hm,fee,early,below,above,cost⟩ := cuts (max a b)
  let S : Finset ℕ := {a,b}
  have members (n : ℕ) (hn : n ∈ S) : n = a ∨ n = b := by simpa [S] using hn
  have positive n (hn : n ∈ S) : 0 < n := (members n hn).elim (· ▸ ha) (· ▸ hb)
  have separate n (hn : n ∈ S) k (hk : k ∈ S) (meet : Meets n k) : n = k := by
    rcases members n hn with rfl | rfl <;> rcases members k hk with rfl | rfl
    · rfl
    · exact (disjoint meet).elim
    · obtain ⟨i,l,eq⟩ := meet
      exact (disjoint ⟨l,i,eq.symm⟩).elim
    · rfl
  have early' n (hn : n ∈ S) : ∀ t ∈ T, h^[j] n < t :=
    early n (positive n hn) ((members n hn).elim (· ▸ le_max_left a b) (· ▸ le_max_right a b))
  have card : S.card = 2 := by simp [S,ne]
  have lower := crossing_budget_of_collision_moment S T j lo hi positive separate early'
    below above u hK hc hm fee
  rw [card] at lower
  norm_num at lower
  exact (not_lt_of_ge lower) cost

/-- Count crossings of a band of consecutive cuts. Each source to the far left
that jumps into the band costs at most its width, as does the centre itself. -/
theorem band_crossing_budget (S : Finset ℕ) (t U H : ℕ)
    (positive : ∀ a ∈ S, 0 < a) (early : ∀ a ∈ S, a ≤ t)
    (separate : ∀ a ∈ S, ∀ b ∈ S, Meets a b → a = b) :
    S.card * H ≤ (((Finset.range (t-U)).filter (fun n => t < h n)).card + 1) * H
      + ∑ n ∈ (Finset.Ico (t-U) (t+H)).erase t, n.divisors.card := by
  classical
  let T := Finset.Ioc t (t+H)
  let far := (Finset.range (t-U)).filter (fun n => t < h n)
  let E := insert t far
  let M := (Finset.Ico (t-U) (t+H)).erase t
  have bounds (c : T) : t < c.val ∧ c.val ≤ t+H := Finset.mem_Ioc.mp c.property
  have crossing (a : S) (c : T) :=
    first_crossing (positive _ a.property) ((early _ a.property).trans_lt (bounds c).1)
  choose k left right using crossing
  let x := fun (a : S) (c : T) => h^[k a c] a.val
  let origin := fun n => if n ∈ E then t else n
  let encode := fun z : S × T => Sigma.mk (β:=fun _ : ℕ => ℕ)
    (x z.1 z.2) (z.2.val - (origin (x z.1 z.2) + 1))
  let exterior := E.sigma (fun _ => Finset.range H)
  let interior := M.sigma (fun n => Finset.range n.divisors.card)
  have count := Finset.card_le_card_of_injOn (s:=Finset.univ)
    (t:=exterior ∪ interior) encode (by
      rintro ⟨a,c⟩ _
      have bc := bounds c
      have l : x a c < c.val := left a c
      have r : c.val ≤ h (x a c) := right a c
      by_cases he : x a c ∈ E
      · apply Finset.mem_union_left
        apply Finset.mem_sigma.mpr
        exact ⟨he, Finset.mem_range.mpr (by simp only [encode, origin, if_pos he]; omega)⟩
      · have ne : x a c ≠ t := fun eq => he (eq ▸ Finset.mem_insert_self _ _)
        have lower : t-U ≤ x a c := by
          by_contra! low
          exact he (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr low, bc.1.trans_le r⟩))
        have mid : x a c ∈ M := Finset.mem_erase.mpr
          ⟨ne,Finset.mem_Ico.mpr ⟨lower,l.trans_le bc.2⟩⟩
        change c.val ≤ x a c + (x a c).divisors.card at r
        apply Finset.mem_union_right
        apply Finset.mem_sigma.mpr
        exact ⟨mid, Finset.mem_range.mpr (by simp only [encode, origin, if_neg he]; omega)⟩) (by
      rintro ⟨a,c⟩ _ ⟨b,d⟩ _ same
      have eq := congrArg Sigma.fst same
      change x a c = x b d at eq
      have off := congrArg (fun w : Σ _ : ℕ, ℕ => w.2) same
      change c.val - (origin (x a c) + 1) = d.val - (origin (x b d) + 1) at off
      rw [← eq] at off
      have orig_lt (v : S) (w : T) : origin (x v w) < w.val := by
        by_cases he : x v w ∈ E
        · simpa only [origin, if_pos he] using (bounds w).1
        · simpa only [origin, if_neg he] using left v w
      have lc := orig_lt a c
      have ld := orig_lt b d
      rw [← eq] at ld
      have cd : c.val = d.val := by omega
      exact Prod.ext (Subtype.ext (separate _ a.property _ b.property ⟨k a c,k b d,eq⟩))
        (Subtype.ext cd))
  have size := count.trans (Finset.card_union_le exterior interior)
  have bound := Nat.mul_le_mul_right H (Finset.card_insert_le t far)
  calc
    S.card * H ≤ E.card * H + ∑ n ∈ M, n.divisors.card := by
      simpa [T, exterior, interior] using size
    _ ≤ _ := Nat.add_le_add_right bound _

/-- Every positive orbit starting below t enters [t,t+L] when all jumps
crossing t end within that window. -/
theorem orbit_enters_window {a t L : ℕ} (pos : 0 < a) (before : a < t)
    (short : ∀ n < t, h n ≤ t+L) : ∃ j : ℕ, h^[j] a ∈ Finset.Icc t (t+L) := by
  obtain ⟨i,lo,hi⟩ := first_crossing pos before
  exact ⟨i+1,by rw [Function.iterate_succ_apply']; exact Finset.mem_Icc.mpr ⟨hi,short _ lo⟩⟩

/-- A divisor barrier with K uncontrolled last sites allows at most K
disjoint orbits from the entire prefix through n. -/
theorem component_budget_of_divisor_barrier (S : Finset ℕ) {n K : ℕ}
    (width : 0 < K) (fits : K ≤ n) (starts : ∀ a ∈ S, 0 < a ∧ a ≤ n)
    (separate : ∀ a ∈ S, ∀ b ∈ S, Meets a b → a = b)
    (barrier : ∀ m, 0 < m → m+K ≤ n → m.divisors.card ≤ n-m) : S.card ≤ K := by
  classical
  let t := n-K+1
  have ht : t ≤ n := by dsimp [t]; omega
  have hit (a : S) : ∃ j, h^[j] a.val ∈ Finset.Icc t n := by
    obtain ⟨pos,early⟩ := starts _ a.property
    by_cases inside : t ≤ a.val
    · exact ⟨0,Finset.mem_Icc.mpr ⟨inside,early⟩⟩
    · obtain ⟨j,lo,hi⟩ := first_crossing pos (Nat.lt_of_not_ge inside)
      have lower := iterate_bound pos j
      have bound := barrier (h^[j] a.val) (by omega) (by dsimp [t] at lo; omega)
      refine ⟨j+1,?_⟩
      rw [Function.iterate_succ_apply']
      exact Finset.mem_Icc.mpr ⟨hi,by dsimp [h]; omega⟩
  choose k hk using hit
  have count := Finset.card_le_card_of_injOn (s:=Finset.univ) (t:=Finset.Icc t n)
    (fun a : S => h^[k a] a.val) (fun a _ => hk a)
    (fun a _ b _ eq => Subtype.ext (separate _ a.property _ b.property ⟨k a,k b,eq⟩))
  rw [Nat.card_Icc] at count
  simpa [t, show n + 1 - (n-K+1) = K by omega] using count

/-- Source positions and unverified adjacent pairs rule out only so many
windows. All positions of the chosen window may depend on the finite data. -/
theorem exists_linked_window (F : Finset ℕ) {B N L : ℕ}
    (budget : B + L + L*F.card + excessJump N L < N) :
    ∃ t : ℕ, B < t ∧ t+L ≤ N ∧ (∀ n < t, h n ≤ t+L) ∧
      ∀ d, t ≤ d → d < t+L → d ∉ F := by
  classical
  let badJumps := (Finset.range N).biUnion (fun n =>
    Finset.Ico (n+1) (n+1+(n.divisors.card-L)))
  let badEdges := F.biUnion (fun d => (Finset.range L).image (fun i => d-i))
  have jcard : badJumps.card ≤ excessJump N L := by
    calc
      _ ≤ ∑ n ∈ Finset.range N, (Finset.Ico (n+1) (n+1+(n.divisors.card-L))).card :=
        Finset.card_biUnion_le
      _ = _ := by simp [excessJump]
  have ecard : badEdges.card ≤ L*F.card := by
    calc
      _ ≤ ∑ d ∈ F, ((Finset.range L).image (fun i => d-i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ F, L := Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by simp)
      _ = _ := by simp [Nat.mul_comm]
  have uc := (Finset.card_union_le badJumps badEdges).trans (Nat.add_le_add jcard ecard)
  have notSub : ¬ Finset.Icc (B+1) (N-L) ⊆ badJumps ∪ badEdges := by
    intro sub
    have size := (Finset.card_le_card sub).trans uc
    rw [Nat.card_Icc] at size
    omega
  obtain ⟨t,ht,out⟩ := Finset.not_subset.mp notSub
  obtain ⟨low,high⟩ := Finset.mem_Icc.mp ht
  have within : t+L ≤ N := by omega
  refine ⟨t,by omega,within,?_,?_⟩
  · intro n hn
    by_contra! long
    have ar : t+L < n+n.divisors.card := long
    apply out
    apply Finset.mem_union_left
    exact Finset.mem_biUnion.mpr ⟨n,Finset.mem_range.mpr (by omega),
      Finset.mem_Ico.mpr ⟨by omega,by omega⟩⟩
  · intro d lower upper mem
    apply out
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨d,mem,Finset.mem_image.mpr
      ⟨d-t,Finset.mem_range.mpr (by omega),by omega⟩⟩

private theorem same_label_across_window {P : ℕ → Prop} {t L : ℕ}
    (links : ∀ d, t ≤ d → d < t+L → (P d ↔ P (d+1))) :
    ∀ j ≤ L, P t ↔ P (t+j) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro le
    exact (ih (by omega)).trans (links (t+j) (by omega) (by omega))

/-- Finite certificate using different meeting points for different adjacent
pairs. All positive starts up to B then have intersecting forward orbits. -/
theorem joins_by_adjacent_coverage (F : Finset ℕ) {B N L : ℕ}
    (budget : B + L + L*F.card + excessJump N L < N)
    (cert : ∀ n, B < n → n < N → n ∉ F → Meets n (n+1))
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (ab : a ≤ B) (bb : b ≤ B) : Meets a b := by
  obtain ⟨t,low,high,short,noGap⟩ := exists_linked_window F budget
  let P := fun n => Meets n b
  have inv : Invariant P := fun n _ => meets_step n b
  have links (d : ℕ) (lo : t ≤ d) (hi : d < t+L) : P d ↔ P (d+1) := by
    obtain ⟨i,j,eq⟩ := cert d (by omega) (by omega) (noGap d lo hi)
    rw [← iterate_invariant inv (show 0 < d by omega) i,eq,iterate_invariant inv (by omega)]
  have start (s : ℕ) (pos : 0 < s) (small : s ≤ B) : P t ↔ P s := by
    obtain ⟨j,m⟩ := orbit_enters_window pos (show s < t by omega) short
    obtain ⟨lower,upper⟩ := Finset.mem_Icc.mp m
    have eq : t+(h^[j] s-t) = h^[j] s := by omega
    have same := same_label_across_window links (h^[j] s-t) (by omega)
    rw [eq] at same
    exact same.trans (iterate_invariant inv pos j)
  exact ((start a ha ab).symm.trans (start b hb bb)).mpr ⟨0,0,rfl⟩

theorem excess_moment_bound (N L : ℕ) :
    4*L*excessJump N L ≤ N*(N.log2+1)^3 := by
  calc
    _ = ∑ n ∈ Finset.range N, 4*L*(n.divisors.card-L) := by
      rw [excessJump, Finset.mul_sum]
    _ ≤ ∑ n ∈ Finset.range N, n.divisors.card^2 := by
      apply Finset.sum_le_sum
      intro n _
      rcases le_total L n.divisors.card with le | le
      · have eq := Nat.sub_add_cancel le
        nlinarith [sq_nonneg ((n.divisors.card : ℤ)-2*(L : ℤ)),
          Nat.mul_sub_left_distrib (4*L) n.divisors.card L]
      · simp [Nat.sub_eq_zero_of_le le]
    _ ≤ _ := divisor_second_moment N

/-- Counting omitted adjacent links alone is sufficient. The cutoff N may be
chosen after the target range [1,B] is given. -/
theorem joins_by_link_count (F : Finset ℕ) {B N : ℕ}
    (few : 2*B + ((N.log2+1)^3+1)*(F.card+1) < N)
    (cert : ∀ n, B < n → n < N → n ∉ F → Meets n (n+1))
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (ab : a ≤ B) (bb : b ≤ B) : Meets a b := by
  let H := (N.log2+1)^3
  let L := (H+1)/2
  have hp : 0 < H := by dsimp [H]; positivity
  have lo : H ≤ 2*L := by dsimp [L]; omega
  have hi : 2*L ≤ H+1 := by dsimp [L]; omega
  have lp : 0 < 2*L := by omega
  have bound := (excess_moment_bound N L).trans (Nat.mul_le_mul_left N lo)
  have half : 2*excessJump N L ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ lp
    nlinarith only [bound]
  have edges := Nat.mul_le_mul_right (F.card+1) hi
  change 2*B+(H+1)*(F.card+1) < N at few
  apply joins_by_adjacent_coverage F (L:=L) (N:=N) _ cert ha hb ab bb
  nlinarith only [edges,half,few]

/-- A single disjoint pair imposes a lower bound on the number of exceptional
adjacencies, even when all other pairs are followed for unlimited time. -/
theorem adjacent_lower_bound_of_disjoint {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (apart : ¬ Meets a b) (N : ℕ) (F : Finset ℕ)
    (cert : ∀ n, max a b < n → n < N → n ∉ F → Meets n (n+1)) :
    N ≤ 2*max a b + ((N.log2+1)^3+1)*(F.card+1) := by
  by_contra! few
  exact apart (joins_by_link_count F few cert ha hb (le_max_left _ _) (le_max_right _ _))

/-- Links whose two orbits have no common value in their first T+1 terms. -/
def unresolvedLinks (N T : ℕ) : Finset ℕ :=
  (Finset.Ico 1 N).filter fun n =>
    Disjoint ((Finset.range (T+1)).image (fun i => h^[i] n))
      ((Finset.range (T+1)).image (fun j => h^[j] (n+1)))

private theorem cert_of_resolved {N T n : ℕ} (pos : 0 < n) (lt : n < N)
    (mem : n ∉ unresolvedLinks N T) : Meets n (n+1) := by
  have overlap : ¬ Disjoint ((Finset.range (T+1)).image (fun i => h^[i] n))
      ((Finset.range (T+1)).image (fun j => h^[j] (n+1))) := by
    intro dis
    exact mem (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨pos,lt⟩,dis⟩)
  obtain ⟨v,m1,m2⟩ := Finset.not_disjoint_iff.mp overlap
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp m1
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp m2
  exact ⟨i,j,hi.trans hj.symm⟩

private theorem large_count_cut (B : ℕ) : ∃ N : ℕ, 2*B+((N.log2+1)^3+1) < N := by
  let k := B+128
  refine ⟨2^(4*k),?_⟩
  rw [Nat.log2_two_pow]
  have bound : (k+1)^4 ≤ 2^(4*k) := by
    rw [Nat.mul_comm 4 k, pow_mul]
    exact Nat.pow_le_pow_left k.lt_two_pow_self 4
  have big : 2*B+((4*k+1)^3+1) < (k+1)^4 := by
    dsimp [k]
    nlinarith only [Nat.zero_le (B^2),Nat.zero_le (B^3),Nat.zero_le (B^4),Nat.zero_le B]
  exact big.trans_le bound

/-- Exact finite-data criterion: the unverified adjacent pairs can have
different orbit lengths, and the remaining pairs need no certificates. -/
theorem conjecture_iff_sparse_unresolved :
    Conjecture ↔ ∀ B : ℕ, ∃ N T : ℕ,
      2*B+((N.log2+1)^3+1)*((unresolvedLinks N T).card+1) < N := by
  constructor
  · intro hc B
    obtain ⟨N,big⟩ := large_count_cut B
    have joins (n : ℕ) : ∃ i j : ℕ, h^[i] (n+1) = h^[j] (n+1+1) :=
      hc _ _ (by omega) (by omega)
    choose i j eq using joins
    let T := ∑ n ∈ Finset.range N, (i n+j n)
    have empty : unresolvedLinks N T = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro n mem
      obtain ⟨inCut,dis⟩ := Finset.mem_filter.mp mem
      obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp inCut
      obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have bound : i v+j v ≤ T := Finset.single_le_sum (f:=fun n => i n+j n)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      apply Finset.disjoint_left.mp dis
      · exact Finset.mem_image.mpr ⟨i v,Finset.mem_range.mpr (by omega),rfl⟩
      · exact Finset.mem_image.mpr ⟨j v,Finset.mem_range.mpr (by omega),(eq v).symm⟩
    exact ⟨N,T,by simpa [empty] using big⟩
  · intro frequent a b ha hb
    obtain ⟨N,T,few⟩ := frequent (max a b)
    exact joins_by_link_count _ few (fun n lo hi => cert_of_resolved (by omega) hi)
      ha hb (le_max_left _ _) (le_max_right _ _)

end Spiro
