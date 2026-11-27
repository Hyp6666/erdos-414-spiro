import Spiro
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Spiro

private abbrev FourFactors := ℕ × ℕ × ℕ × ℕ

private def box (N : ℕ) (i : ℕ × ℕ × ℕ) : Finset FourFactors :=
  let a := 2^i.1
  let b := 2^i.2.1
  let c := 2^i.2.2
  Finset.Ico a (2*a) ×ˢ Finset.Ico b (2*b) ×ˢ Finset.Ico c (2*c) ×ˢ
    Finset.Icc 1 (N/(a*b*c))

private theorem box_card (N : ℕ) (i : ℕ × ℕ × ℕ) : (box N i).card ≤ N := by
  simp only [box, Finset.card_product, Nat.card_Ico, Nat.card_Icc, Nat.add_sub_cancel]
  simp only [two_mul, Nat.add_sub_cancel, Nat.add_sub_cancel_left]
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm]
  exact Nat.div_mul_le_self _ _

private theorem in_bin {a N : ℕ} (pos : 0 < a) (le : a ≤ N) :
    a.log2 ∈ Finset.range (N.log2+1) ∧ a ∈ Finset.Ico (2^a.log2) (2*2^a.log2) := by
  refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_log2 (by omega : N ≠ 0)).mpr (((Nat.le_log2 pos.ne').mp le_rfl).trans le))), Finset.mem_Ico.mpr ⟨?_,?_⟩⟩
  · exact (Nat.le_log2 pos.ne').mp le_rfl
  · simpa [pow_succ,Nat.mul_comm] using (Nat.lt_log2_self (n:=a))

/-- An explicit upper bound for the second divisor moment. A pair of divisors
g*u and g*v of n, with g their gcd, is encoded by n=g*u*v*w. -/
theorem divisor_second_moment (N : ℕ) :
    ∑ n ∈ Finset.range N, n.divisors.card^2 ≤ N*(N.log2+1)^3 := by
  let ids := Finset.range (N.log2+1)
  let triples := ids ×ˢ ids ×ˢ ids
  let boxes := triples.biUnion (box N)
  let decode (q : FourFactors) : (Σ _n : ℕ, ℕ × ℕ) :=
    ⟨q.1*q.2.1*q.2.2.1*q.2.2.2, q.1*q.2.1, q.1*q.2.2.1⟩
  let S := (Finset.range N).sigma (fun n => n.divisors ×ˢ n.divisors)
  have cover : S ⊆ boxes.image decode := by
    rintro ⟨n,d,e⟩ mem
    obtain ⟨hn,hde⟩ := Finset.mem_sigma.mp mem
    obtain ⟨hd,he⟩ := Finset.mem_product.mp hde
    have dp := Nat.pos_of_mem_divisors hd
    have np := (Nat.mem_divisors.mp hd).2
    have gp := Nat.gcd_pos_of_pos_left e dp
    let g := d.gcd e
    let u := d/g
    let v := e/g
    let w := n/(d.lcm e)
    have du : g*u = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)
    have ev : g*v = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)
    have lcm : g*u*v = d.lcm e := by
      apply Nat.eq_of_mul_eq_mul_left gp
      calc
        _ = (g*u)*(g*v) := by ring
        _ = _ := by rw [du,ev]; exact (Nat.gcd_mul_lcm d e).symm
    have eq : g*u*v*w = n := by
      rw [lcm]
      exact Nat.mul_div_cancel' (Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors he))
    have pp : 0 < g*u*v*w := eq ▸ Nat.pos_of_ne_zero np
    have pguv := Nat.pos_of_mul_pos_right pp
    have pw := Nat.pos_of_mul_pos_left pp
    have pgu := Nat.pos_of_mul_pos_right pguv
    have pv := Nat.pos_of_mul_pos_left pguv
    have pg := Nat.pos_of_mul_pos_right pgu
    have pu := Nat.pos_of_mul_pos_left pgu
    have nle : g*u*v*w ≤ N := eq ▸ Nat.le_of_lt (Finset.mem_range.mp hn)
    have abcle := (Nat.le_mul_of_pos_right _ pw).trans nle
    have able := (Nat.le_mul_of_pos_right _ pv).trans abcle
    obtain ⟨gi,gb⟩ := in_bin pg ((Nat.le_mul_of_pos_right _ pu).trans able)
    obtain ⟨ui,ub⟩ := in_bin pu ((Nat.le_mul_of_pos_left _ pg).trans able)
    obtain ⟨vi,vb⟩ := in_bin pv ((Nat.le_mul_of_pos_left _ pgu).trans abcle)
    have base := Nat.mul_le_mul (Nat.mul_le_mul (Finset.mem_Ico.mp gb).1
      (Finset.mem_Ico.mp ub).1) (Finset.mem_Ico.mp vb).1
    have wb : w ≤ N/(2^g.log2*2^u.log2*2^v.log2) := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      exact (Nat.mul_le_mul_left w base).trans (by simpa [Nat.mul_comm w] using nle)
    refine Finset.mem_image.mpr ⟨(g,u,v,w), Finset.mem_biUnion.mpr ⟨(g.log2,u.log2,v.log2),
      Finset.mem_product.mpr ⟨gi, Finset.mem_product.mpr ⟨ui,vi⟩⟩, ?_⟩, ?_⟩
    · exact Finset.mem_product.mpr ⟨gb,Finset.mem_product.mpr ⟨ub,Finset.mem_product.mpr
        ⟨vb,Finset.mem_Icc.mpr ⟨pw,wb⟩⟩⟩⟩
    · change (⟨g*u*v*w,(g*u,g*v)⟩ : Σ _ : ℕ, ℕ × ℕ) = _
      rw [eq,du,ev]
  calc
    _ = S.card := by simp [S,Finset.card_sigma,pow_two]
    _ ≤ (boxes.image decode).card := Finset.card_le_card cover
    _ ≤ boxes.card := Finset.card_image_le
    _ ≤ ∑ i ∈ triples, (box N i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ triples, N := Finset.sum_le_sum fun i _ => box_card N i
    _ = _ := by simp [triples,ids]; ring

/-- A set containing the part of a prescribed orbit below N has at least
(N-a)^2 divided by the second moment many members. -/
theorem orbit_cardinality_bound {a N : ℕ} (ha : 0 < a) (F : Finset ℕ)
    (sub : F ⊆ Finset.range N) (covered : ∀ i : ℕ, h^[i] a < N → h^[i] a ∈ F) :
    (N-a)^2 ≤ F.card*(N*(N.log2+1)^3) := by
  let S := Finset.range N \ F
  have avoids (i : ℕ) : h^[i] a ∉ S := by
    intro m
    obtain ⟨inside,no⟩ := Finset.mem_sdiff.mp m
    exact no (covered i (Finset.mem_range.mp inside))
  have dist := distance_le_missing_weight S N ha avoids
  have exactWeight : missingWeight S N = ∑ n ∈ F, n.divisors.card := by
    have eq : ((Finset.range N).filter (fun n => n ∉ S)) = F := by
      ext n
      simp only [Finset.mem_filter, S, Finset.mem_sdiff]
      constructor
      · tauto
      · exact fun mem => ⟨sub mem,by tauto⟩
    rw [← eq, Finset.sum_filter]
    simp [missingWeight,ite_not]
  rw [exactWeight] at dist
  have cauchy := Finset.sum_mul_sq_le_sq_mul_sq (R:=ℕ) F (fun _ => 1) (fun n => n.divisors.card)
  simp only [one_mul,one_pow,Finset.sum_const,smul_eq_mul,mul_one] at cauchy
  calc
    _ ≤ (∑ n ∈ F, n.divisors.card)^2 := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := cauchy
    _ ≤ _ := Nat.mul_le_mul_left _ ((Finset.sum_le_sum_of_subset sub).trans (divisor_second_moment N))

/-- One permanent odd orbit forces many distinct permanently odd starts,
each disjoint from its own double. -/
theorem many_disjoint_doubles {a : ℕ} (permanent : ∀ i : ℕ, Odd (h^[i] a)) (N : ℕ) :
    ∃ F ⊆ Finset.range N, (N-a)^2 ≤ F.card*(N*(N.log2+1)^3) ∧
      ∀ b ∈ F, (∀ j : ℕ, Odd (h^[j] b)) ∧ ¬ Meets b (2*b) := by
  classical
  let F := (Finset.range N).filter (fun b => ∃ i : ℕ, b = h^[i] a)
  have sub : F ⊆ Finset.range N := Finset.filter_subset _ _
  refine ⟨F,sub,orbit_cardinality_bound (show Odd a from permanent 0).pos F sub
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,i,rfl⟩),?_⟩
  intro b hb
  obtain ⟨i,rfl⟩ := (Finset.mem_filter.mp hb).2
  have po (j : ℕ) : Odd (h^[j] (h^[i] a)) := by
    rw [← Function.iterate_add_apply]
    exact permanent _
  exact ⟨po,disjoint_double_of_all_odd _ po⟩

/-- Selected crossings of a square have bounded multiplicity even when their
jump exponents differ. The bound is independent of the square and the exponents. -/
theorem distinct_square_exits {s T : ℕ} (D : Finset ℕ) (k t : ℕ → ℕ)
    (before : ∀ j ∈ D, j ≤ s^2) (bin : ∀ j ∈ D, j ≤ 2^(k j))
    (lo : ∀ j ∈ D, 2 ≤ t j) (hi : ∀ j ∈ D, t j ≤ T)
    (jump : ∀ j ∈ D, (s^2-j).divisors.card = 2^(k j)*t j) :
    D.card ≤ ((D.image (fun j => h (s^2-j))).card * (T.log2+1)) * (T+1) := by
  classical
  let exit := fun j => h (s^2-j)
  let e := fun j => exit j-s^2
  have identity {j : ℕ} (hj : j ∈ D) : e j+j = 2^(k j)*t j := by
    have step := jump j hj
    have bound := bin j hj
    have ge := Nat.mul_le_mul_left (2^(k j)) (lo j hj)
    have inside := before j hj
    dsimp [e,exit,h]; omega
  have limits {j : ℕ} (hj : j ∈ D) : k j ≤ (e j).log2 ∧ (e j).log2-k j ≤ T.log2 := by
    have eq := identity hj
    have ge := Nat.mul_le_mul_left (2^(k j)) (lo j hj)
    have lb := bin j hj
    have low : 2^(k j) ≤ e j := by omega
    have ep : e j ≠ 0 := (lt_of_lt_of_le (pow_pos (by decide : 0 < (2:ℕ)) _) low).ne'
    have top := Nat.mul_lt_mul_of_pos_left ((hi j hj).trans_lt (Nat.lt_log2_self (n:=T)))
      (show 0 < (2:ℕ)^(k j) by positivity)
    have cap : e j < 2^(k j + (T.log2+1)) := by rw [pow_add]; omega
    exact ⟨(Nat.le_log2 ep).mpr low, by
      have smaller := Nat.log_lt_of_lt_pow ep cap
      rw [← Nat.log2_eq_log_two] at smaller; omega⟩
  let enc := fun j => ((exit j,(e j).log2-k j),t j)
  have count := Finset.card_le_card_of_injOn (s:=D)
    (t:=(D.image exit ×ˢ Finset.range (T.log2+1)) ×ˢ Finset.range (T+1)) enc
    (fun j hj => Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hj,Finset.mem_range.mpr (Nat.lt_succ_of_le (limits hj).2)⟩,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hi j hj))⟩) (by
      intro i ai j aj same
      have x := congrArg (fun z : (ℕ × ℕ) × ℕ => z.1.1) same
      have y := congrArg (fun z : (ℕ × ℕ) × ℕ => z.1.2) same
      have z := congrArg (fun z : (ℕ × ℕ) × ℕ => z.2) same
      change exit i = exit j at x
      change (e i).log2-k i = (e j).log2-k j at y
      change t i = t j at z
      have ej : e i = e j := congrArg (·-s^2) x
      rw [ej] at y
      have ri := (limits ai).1
      rw [ej] at ri
      have rj := (limits aj).1
      have ke : k i = k j := by omega
      have ii := identity ai
      rw [ej,ke,z] at ii
      have jj := identity aj
      omega)
  simpa [exit] using count

/-- The second moment of Poisson survival is paid for by the drop in the
first moment whenever the total offspring intensity is subcritical. -/
theorem poisson_generation_loss {ι : Type*} (S : Finset ι) (previous rate : ι → ℝ)
    (nonneg : ∀ b ∈ S, 0 ≤ rate b)
    (capacity : ∑ b ∈ S, rate b ≤ ∑ b ∈ S, previous b) :
    ∑ b ∈ S, (1 - Real.exp (-rate b))^2 ≤
      2*((∑ b ∈ S, previous b) - ∑ b ∈ S, (1 - Real.exp (-rate b))) := by
  let q := fun b => 1 - Real.exp (-rate b)
  have pointwise (b : ι) (hb : b ∈ S) : (q b)^2 ≤ 2*(rate b-q b) := by
    have hq : 0 ≤ q b := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (nonneg b hb)))
    have small : |q b| < 1 := by
      rw [abs_of_nonneg hq]
      dsimp [q]
      linarith [Real.exp_pos (-rate b)]
    have series := Real.hasSum_pow_div_log_of_abs_lt_one small
    have first := sum_le_hasSum (Finset.range 2) (fun _ _ => by positivity) series
    have complement : 1 - q b = Real.exp (-rate b) := by dsimp [q]; ring
    rw [complement, Real.log_exp] at first
    norm_num [Finset.sum_range_succ] at first
    calc
      (q b)^2 = 2*((q b+(q b)^2/2)-q b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_right first _) (by norm_num)
  calc
    _ ≤ ∑ b ∈ S, 2*(rate b-q b) := Finset.sum_le_sum pointwise
    _ = 2*((∑ b ∈ S, rate b) - ∑ b ∈ S, q b) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    _ ≤ _ := by change 2*(_ - _) ≤ 2*((∑ b ∈ S, previous b) - ∑ b ∈ S, q b); linarith

/-- Accumulating the one-generation loss over the second half of the
generations gives a quadratic decay bound for the mean squared survival. -/
theorem survival_second_moment (mean squareMean : ℕ → ℝ)
    (positive : ∀ i, 0 ≤ mean i) (decreasing : Antitone squareMean)
    (loss : ∀ i, squareMean (i+1) ≤ 2*(mean i-mean (i+1)))
    (average : ∀ i : ℕ, ((i : ℝ)+2)*mean i ≤ 2) (k : ℕ) :
    ((k : ℝ)+1)^2 * squareMean (2*k+1) ≤ 4 := by
  have block (length stop : ℕ) (fits : k+length ≤ stop) :
      (length : ℝ)*squareMean stop ≤ 2*(mean k-mean (k+length)) := by
    induction length with
    | zero => simp
    | succ i ih =>
      have prior := ih (show k+i ≤ stop by omega)
      have next := (decreasing (show k+i+1 ≤ stop by omega)).trans (loss (k+i))
      rw [Nat.cast_succ, Nat.add_succ]
      linarith
  have cost := block (k+1) (2*k+1) (by omega)
  rw [Nat.cast_succ] at cost
  have upper : ((k : ℝ)+1)*squareMean (2*k+1) ≤ 2*mean k := by
    linarith [positive (k+(k+1))]
  have scaled := mul_le_mul_of_nonneg_left upper (show 0 ≤ (k : ℝ)+1 by positivity)
  nlinarith [average k, positive k]

/-- Seeds in a finite set whose synchronous iterates agree with the marked seed. -/
def synchronousFiber (A : Finset ℕ) (a i : ℕ) : Finset ℕ :=
  A.filter (fun b => h^[i] b = h^[i] a)

/-- A weighted count of the seeds first joining at distinct generations is
bounded by the size of the final fiber of the marked seed. -/
theorem first_meeting_score_le_fiber (A : Finset ℕ) {a : ℕ} (ha : a ∈ A)
    (u : ℕ → ℝ) (K : ℝ) (fee : ∀ i, K * u i ≤ 1) (j : ℕ) :
    1 + K * (∑ i ∈ Finset.range j, u i *
      (((synchronousFiber A a (i+1) \ synchronousFiber A a i).card : ℕ) : ℝ)) ≤
      ((synchronousFiber A a j).card : ℝ) := by
  induction j with
  | zero =>
    have ne : (synchronousFiber A a 0).Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
    simpa using (show (1 : ℝ) ≤ ((synchronousFiber A a 0).card : ℝ) by
      exact_mod_cast Finset.card_pos.mpr ne)
  | succ j ih =>
    have sub : synchronousFiber A a j ⊆ synchronousFiber A a (j+1) := by
      intro b hb
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨mem, by
        simpa only [Function.iterate_succ_apply'] using congrArg h eq⟩
    let d := (synchronousFiber A a (j+1) \ synchronousFiber A a j).card
    have sizes : (d : ℝ) + ((synchronousFiber A a j).card : ℝ) =
        ((synchronousFiber A a (j+1)).card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card sub
    have pay := mul_le_mul_of_nonneg_right (fee j) (show (0 : ℝ) ≤ (d : ℝ) by positivity)
    rw [Finset.sum_range_succ, mul_add, ← mul_assoc K]
    change 1 + (_ + K * u j * (d : ℝ)) ≤ _
    linarith

/-- Bound the total weight of distinct endpoints using a quadratic statistic
on marked seeds. A large fiber pays with its cardinality. A small fiber pays
with the squared deviation of one of its seeds. -/
theorem image_weight_le_collision_moment (A : Finset ℕ) (f : ℕ → ℕ)
    (weight score : ℕ → ℝ) {K c m : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hm : c < m)
    (positive : ∀ x, 0 ≤ weight x)
    (capacity : ∀ a ∈ A, 1 + K * score a ≤
      ((A.filter (fun b => f b = f a)).card : ℝ)) :
    ∑ x ∈ A.image f, weight x ≤
      (∑ a ∈ A, weight (f a)) / (1 + K*c) +
      (∑ a ∈ A, weight (f a) * (score a - m)^2) / (m-c)^2 := by
  let fiber (x : ℕ) := A.filter (fun b => f b = x)
  let cost (a : ℕ) := weight (f a) / (1+K*c) + weight (f a) * (score a-m)^2 / (m-c)^2
  have base : 0 < 1+K*c := by positivity
  have dev : 0 < (m-c)^2 := sq_pos_of_pos (sub_pos.mpr hm)
  have cheap (a : ℕ) : 0 ≤ cost a := add_nonneg (div_nonneg (positive _) base.le)
    (div_nonneg (mul_nonneg (positive _) (sq_nonneg _)) dev.le)
  have point (x : ℕ) (hx : x ∈ A.image f) : weight x ≤ ∑ a ∈ fiber x, cost a := by
    by_cases large : 1+K*c ≤ ((fiber x).card : ℝ)
    · calc
        weight x ≤ ((fiber x).card : ℝ) * (weight x / (1+K*c)) := by
          rw [← mul_div_assoc, le_div_iff₀ base]
          nlinarith [mul_le_mul_of_nonneg_right large (positive x)]
        _ = ∑ _a ∈ fiber x, weight x / (1+K*c) := by simp
        _ ≤ ∑ a ∈ fiber x, cost a := Finset.sum_le_sum fun a ha => by
          have eq := (Finset.mem_filter.mp ha).2
          change f a = x at eq
          dsimp [cost]
          rw [eq]
          exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (positive _) (sq_nonneg _)) dev.le)
    · obtain ⟨a,mem,eq⟩ := Finset.mem_image.mp hx
      have inc : a ∈ fiber x := Finset.mem_filter.mpr ⟨mem,eq⟩
      have cap := capacity a mem
      rw [eq] at cap
      change 1+K*score a ≤ ((fiber x).card : ℝ) at cap
      have small : score a ≤ c := by
        apply le_of_not_gt
        intro ht
        exact large ((add_le_add_left (mul_le_mul_of_nonneg_left ht.le hK) 1).trans cap)
      have square : (m-c)^2 ≤ (score a-m)^2 := by
        calc
          _ ≤ (m-score a)^2 := pow_le_pow_left₀ (sub_nonneg.mpr hm.le)
            (sub_le_sub_left small m) _
          _ = _ := by ring
      calc
        weight x = weight (f a) := by rw [eq]
        _ ≤ weight (f a) * (score a-m)^2 / (m-c)^2 :=
          (le_div_iff₀ dev).mpr (mul_le_mul_of_nonneg_left square (positive _))
        _ ≤ cost a := le_add_of_nonneg_left (div_nonneg (positive _) base.le)
        _ ≤ ∑ b ∈ fiber x, cost b := Finset.single_le_sum (fun b _ => cheap b) inc
  calc
    _ ≤ ∑ x ∈ A.image f, ∑ a ∈ fiber x, cost a := Finset.sum_le_sum point
    _ = ∑ a ∈ A, cost a := Finset.sum_fiberwise_of_maps_to
      (fun a ha => Finset.mem_image_of_mem f ha) cost
    _ = _ := by simp only [cost, Finset.sum_add_distrib, Finset.sum_div]

end Spiro
