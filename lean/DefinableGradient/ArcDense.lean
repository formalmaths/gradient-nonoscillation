module

public import DefinableGradient.Definitions
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic.Linarith

/-!
# Differentiability points on a definable real arc

Auxiliary alternative argument for Lemma 2.36. A finite union of convex
sublevel pieces decides the sign immediately to the right of each point.
The Baire theorem then gives an interval of monotonicity and Lebesgue's
theorem supplies a differentiability point.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace DefinableGradient.Arc

/-- Lemma 2.36 (lem:graph-arc), alternative argument. A finite union
of convex sets visited arbitrarily close on the right contains a right interval. -/
theorem right_interval {x : ℝ} {A : Set ℝ} (ha : FiniteConvexUnion A)
    (hf : ∃ᶠ t in 𝓝[>] x, t ∈ A) : ∀ᶠ t in 𝓝[>] x, t ∈ A := by
  obtain ⟨P, hp, hc, rfl⟩ := ha
  let _ := hp.fintype
  have he : ∃ᶠ t in 𝓝[>] x, ∃ C : P, t ∈ C.val := by
    apply hf.mono
    intro t ht
    obtain ⟨C, hC, ht⟩ := ht
    exact ⟨⟨C, hC⟩, ht⟩
  obtain ⟨C, hC⟩ := frequently_exists.mp he
  obtain ⟨d, hd, hd'⟩ := (hC.and_eventually self_mem_nhdsWithin).exists
  filter_upwards [Ioo_mem_nhdsGT (show x < d from hd')] with t ht
  obtain ⟨u, hu, hu'⟩ := (hC.and_eventually (Ioo_mem_nhdsGT ht.1)).exists
  exact ⟨C.val, C.property, (hc C.val C.property).ordConnected.out hu hd
    ⟨hu'.2.le, ht.2.le⟩⟩

/-- Lemma 2.36 (lem:graph-arc), alternative argument. Points where g does
not decrease on moving a distance strictly less than r to the right in I. -/
def side (g : ℝ → ℝ) (I : Set ℝ) (r : ℝ) : Set ℝ :=
  {x ∈ I | ∀ y ∈ I, x < y → y < x + r → g x ≤ g y}

/-- Lemma 2.36 (lem:graph-arc), alternative argument. The weak ordering
condition at a fixed scale defines a closed set. -/
theorem closed_side {g : ℝ → ℝ} {I : Set ℝ} (hI : IsClosed I)
    (hc : ContinuousOn g I) (r : ℝ) : IsClosed (side g I r) := by
  have h : side g I r = I ∩ ⋂ y : I, (Ici y.val ∪ {x : ℝ | x + r ≤ y.val} ∪
      {x ∈ I | g x ≤ g y.val}) := by
    ext x
    simp only [side, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_Ici]
    refine ⟨fun hx ↦ ⟨hx.1, ?_⟩, fun hx ↦ ⟨hx.1, ?_⟩⟩
    · intro y
      by_cases hxy : x < y.val
      · by_cases hy : y.val < x + r
        · exact Or.inr ⟨hx.1, hx.2 _ y.property hxy hy⟩
        · exact Or.inl (Or.inr (le_of_not_gt hy))
      · exact Or.inl (Or.inl (le_of_not_gt hxy))
    · intro y hy hxy hyx
      exact ((hx.2 ⟨y, hy⟩).resolve_left (not_or.mpr ⟨hxy.not_ge, hyx.not_ge⟩)).2
  rw [h]
  refine hI.inter (isClosed_iInter fun y ↦ ?_)
  exact (isClosed_Ici.union (isClosed_le (continuous_id.add continuous_const) continuous_const))
    |>.union (hI.isClosed_le hc continuousOn_const)

/-- Lemma 2.36 (lem:graph-arc), alternative argument. Choose a sign so
that the corresponding function is locally nondecreasing at the left endpoint. -/
def signed (f : ℝ → ℝ) (up : Bool) : ℝ → ℝ := if up then f else -f

/-- Lemma 2.36 (lem:graph-arc), alternative argument. At every point in the
interval one of the two signs works to its immediate right. -/
theorem exists_sign (f : ℝ → ℝ)
    (hlevel : ∀ c : ℝ, FiniteConvexUnion {t ∈ Icc (0 : ℝ) 1 | f t ≤ c})
    {I : Set ℝ} (hI : I ⊆ Icc (0 : ℝ) 1) {x : ℝ} (hx : x ∈ I) :
    ∃ i : Bool × ℕ, x ∈ side (signed f i.1) I (1 / (i.2 + 1 : ℝ)) := by
  have hor : ∃ up : Bool, ∀ᶠ y in 𝓝[>] x, y ∈ I → signed f up x ≤ signed f up y := by
    let A := {t ∈ Icc (0 : ℝ) 1 | f t ≤ f x}
    by_cases h : ∃ᶠ t in 𝓝[>] x, t ∈ A
    · refine ⟨false, ?_⟩
      filter_upwards [right_interval (hlevel (f x)) h] with t ht
      exact fun _ ↦ neg_le_neg ht.2
    · refine ⟨true, ?_⟩
      filter_upwards [not_frequently.mp h] with t ht
      exact fun hi ↦ le_of_not_ge fun hle ↦ ht ⟨hI hi, hle⟩
  obtain ⟨up, hup⟩ := hor
  obtain ⟨z, hz, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hup
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
  refine ⟨(up, n), hx, ?_⟩
  intro y hy hxy hlt
  change y < x + 1 / (n + 1 : ℝ) at hlt
  exact hs (show y ∈ Ioo x z from ⟨hxy, by linarith⟩) hy

#print axioms right_interval
#print axioms side
#print axioms closed_side
#print axioms signed
#print axioms exists_sign

/-- Lemma 2.36 (lem:graph-arc), alternative argument. The countable
closed cover by signs and inverse integer scales has a member with
nonempty interior. Restrict to an interval shorter than that scale. -/
theorem monotone_interval_local (f : ℝ → ℝ) {a b : ℝ} (hc : ContinuousOn f (Icc a b))
    (hlevel : ∀ c : ℝ, FiniteConvexUnion {t ∈ Icc (0 : ℝ) 1 | f t ≤ c})
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∃ c d : ℝ, c < d ∧ Ioo c d ⊆ Ioo a b ∧ ∃ up, MonotoneOn (signed f up) (Ioo c d) := by
  let F := fun i : Bool × ℕ ↦ side (signed f i.1) (Icc a b) (1 / (i.2 + 1 : ℝ))
  have hI := Icc_subset_Icc ha hb
  have hclosed (i : Bool × ℕ) : IsClosed (F i) := by
    apply closed_side isClosed_Icc
    unfold signed
    split
    · exact hc
    · exact hc.neg
  have hcover : Icc a b ⊆ ⋃ i, F i := by
    intro x hx
    exact mem_iUnion.mpr (exists_sign f hlevel hI hx)
  have hex : ∃ i, (interior (F i)).Nonempty := by
    by_contra! h
    have hnone (i : Bool × ℕ) : IsNowhereDense (F i) := by
      rw [IsNowhereDense, (hclosed i).closure_eq]
      exact h i
    have hs := interior_mono hcover
    rw [interior_Icc, interior_iUnion_of_isClosed hclosed hnone] at hs
    exact ((nonempty_Ioo.mpr hab).mono hs).ne_empty rfl
  obtain ⟨i, x, hx⟩ := hex
  obtain ⟨l, r, hlr, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds hx)
  let d := min r (x + 1 / (i.2 + 1 : ℝ))
  have hxd : x < d := lt_min hlr.2 (lt_add_of_pos_right _ (by positivity))
  have hsub : Ioo x d ⊆ interior (F i) :=
    (Ioo_subset_Ioo hlr.1.le (min_le_left _ _)).trans hs
  have hF : F i ⊆ Icc a b := fun _ hy ↦ hy.1
  refine ⟨x, d, hxd, ?_, i.1, ?_⟩
  · rw [← interior_Icc (a := a) (b := b)]
    exact hsub.trans (interior_mono hF)
  · intro y hy z hz hyz
    rcases hyz.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hzy : z < y + 1 / (i.2 + 1 : ℝ) :=
      (hz.2.trans_le (min_le_right _ _)).trans (add_lt_add_left hy.1 _)
    exact (interior_subset (hsub hy)).2 z (hF (interior_subset (hsub hz))) hlt hzy

/-- Lemma 2.36 (lem:graph-arc), alternative argument. Every nonempty
open subinterval has a differentiability point, by the almost-everywhere
differentiability of a monotone real function on the smaller interval. -/
theorem dense_diff_local (f : ℝ → ℝ) {a b : ℝ} (hc : ContinuousOn f (Icc a b))
    (hlevel : ∀ c : ℝ, FiniteConvexUnion {t ∈ Icc (0 : ℝ) 1 | f t ≤ c})
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∃ x ∈ Ioo a b, DifferentiableAt ℝ f x := by
  obtain ⟨c, d, hcd, hsub, up, hmono⟩ := monotone_interval_local f hc hlevel ha hb hab
  have hvol : volume (Ioo c d) ≠ 0 :=
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hcd)).ne'
  obtain ⟨x, hx, hd⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol
    (hmono.ae_differentiableWithinAt measurableSet_Ioo)
  have h := hd.differentiableAt (isOpen_Ioo.mem_nhds hx)
  refine ⟨x, hsub hx, ?_⟩
  cases up
  · simpa only [signed, Bool.false_eq_true, ↓reduceIte, neg_neg] using h.neg
  · exact h

/-- Lemma 2.36 (lem:graph-arc), monotonicity on a subinterval of a continuous arc. -/
theorem monotone_interval (f : ℝ → ℝ) (hc : ContinuousOn f (Icc 0 1))
    (hlevel : ∀ c : ℝ, FiniteConvexUnion {t ∈ Icc (0 : ℝ) 1 | f t ≤ c})
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∃ c d : ℝ, c < d ∧ Ioo c d ⊆ Ioo a b ∧ ∃ up, MonotoneOn (signed f up) (Ioo c d) :=
  monotone_interval_local f (hc.mono (Icc_subset_Icc ha hb)) hlevel ha hb hab

/-- Lemma 2.36 (lem:graph-arc), differentiability points of a continuous arc. -/
theorem dense_diff (f : ℝ → ℝ) (hc : ContinuousOn f (Icc 0 1))
    (hlevel : ∀ c : ℝ, FiniteConvexUnion {t ∈ Icc (0 : ℝ) 1 | f t ≤ c})
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∃ x ∈ Ioo a b, DifferentiableAt ℝ f x :=
  dense_diff_local f (hc.mono (Icc_subset_Icc ha hb)) hlevel ha hb hab

#print axioms monotone_interval_local
#print axioms dense_diff_local
#print axioms monotone_interval
#print axioms dense_diff

end DefinableGradient.Arc
