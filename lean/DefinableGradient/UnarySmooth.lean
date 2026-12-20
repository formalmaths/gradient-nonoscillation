module

public import DefinableGradient.ArcPieces
public import DefinableGradient.ArcContinuity
public import DefinableGradient.ArcDeriv

/-!
# C¹ regularity of a definable unary function near zero

Scalar regularity for Lemma 2.54 (nri:s2:unary). We reuse the one-dimensional
smooth decomposition from Lemma 2.36. Here the function is initially
arbitrary at its finitely many discontinuities.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Unary

/-- Lemma 2.54 (nri:s2:unary), avoid any finite exceptional set on a
short enough right interval. The initial point may be exceptional. -/
theorem avoid_finite {E : Set ℝ} (he : E.Finite) {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Ioo a b, ∀ x ∈ Ioo a c, x ∉ E := by
  have h : ∀ᶠ x in 𝓝[>] a, x ∉ E :=
    he.eventually_cofinite_notMem.filter_mono
      ((nhdsGT_le_nhdsNE a).trans (nhdsNE_le_cofinite a))
  obtain ⟨d, hd, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  obtain ⟨c, hac, hc⟩ := exists_between (lt_min hab hd)
  exact ⟨c, ⟨hac, hc.trans_le (min_le_left _ _)⟩, fun x hx ↦
    hs ⟨hx.1, hx.2.trans_le (hc.le.trans (min_le_right _ _))⟩⟩

/-- Lemma 2.54 (nri:s2:unary), a scalar definable function is differentiable
except at finitely many interior points. Each nonempty open subinterval
contains a smaller closed interval of continuity with nonempty interior. -/
theorem finite_nondiff (S : OMinimal) (f : ℝ → ℝ)
    (hf : S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ f (x 0))) :
    {t ∈ Ioo (0 : ℝ) 1 | ¬DifferentiableAt ℝ f t}.Finite := by
  refine Arc.scalar_finite f ?_ (Arc.bad_def S f hf)
  intro a b ha hb hab
  obtain ⟨c, hc, hclear⟩ := avoid_finite (Arc.finite_discont S f hf) hab
  obtain ⟨d, had, hdc⟩ := exists_between hc.1
  obtain ⟨e, hde, hec⟩ := exists_between hdc
  have hcont : ContinuousOn f (Icc d e) := by
    intro t ht
    suffices ContinuousAt f t from this.continuousWithinAt
    have htc := ht.2.trans_lt hec
    have hat := had.trans_le ht.1
    by_contra hn
    exact hclear t ⟨hat, htc⟩ ⟨⟨ha.trans_lt hat, (htc.trans hc.2).trans_le hb⟩, hn⟩
  obtain ⟨x, hx, hd⟩ := Arc.dense_diff_local f hcont (Arc.sublevel S f hf)
    (ha.trans had.le) ((hec.trans hc.2).le.trans hb) hde
  exact ⟨x, ⟨had.trans hx.1, (hx.2.trans hec).trans hc.2⟩, hd⟩

/-- Lemma 2.54 (nri:s2:unary), scalar regularity on an initial open
interval. Remove the exceptions to differentiability and to continuity
of the derivative simultaneously. -/
theorem near_smooth (S : OMinimal) (f : ℝ → ℝ)
    (hf : S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ f (x 0))) :
    ∃ b ∈ Ioo (0 : ℝ) 1, ContDiffOn ℝ 1 f (Ioo 0 b) := by
  have hd := finite_nondiff S f hf
  have hc := Arc.finite_discont S (deriv f) (Arc.deriv_def S f hf)
  obtain ⟨b, hb, hclear⟩ := avoid_finite (hd.union hc) zero_lt_one
  have hi : Ioo 0 b ⊆ Ioo 0 1 := Ioo_subset_Ioo le_rfl hb.2.le
  refine ⟨b, hb, Arc.smooth_on_open f isOpen_Ioo ?_ ?_⟩
  · intro x hx
    by_contra hn
    exact hclear x hx (Or.inl ⟨hi hx, hn⟩)
  · intro x hx
    by_contra hn
    exact hclear x hx (Or.inr ⟨hi hx, hn⟩)

#print axioms avoid_finite
#print axioms finite_nondiff
#print axioms near_smooth

end DefinableGradient.Unary
