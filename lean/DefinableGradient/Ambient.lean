module

public import DefinableGradient.OpenDomains
public import DefinableGradient.LocalEnd
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The final application of the annular incidence proposition

Theorem 1.3 (nri:unified) uses a singleton of orientations and the negative
of the potential to switch the sign convention of Proposition 7.3.
-/

@[expose] public section
noncomputable section
open Set
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient

/-- Theorem 1.3 (nri:unified). Switch the sign of the
potential and pass from within-derivatives to derivatives on the interior. -/
theorem ambient_flow {n : ℕ+} {I : Set ℝ} {F : Point n → ℝ} {M : Point n → Mat n}
    {θ : ℝ → Point n}
    (hd : ∀ t ∈ I, HasDerivWithinAt θ (metricGradient M F (θ t)) I t) :
    ∀ t ∈ interior I, HasDerivAt θ (-metricGradient M (-F) (θ t)) t := by
  intro t ht
  have hneg : gradient (-F) = -gradient F := by
    ext x
    simp only [gradient, fderiv_neg, map_neg, Pi.neg_apply]
  rw [metricGradient, hneg, Pi.neg_apply, map_neg, neg_neg]
  exact (hd t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)

/-- Theorem 1.3 (nri:unified), the map on the chart preserves its domain. -/
theorem ambient_chart_range {n : ℕ+} (v : ℝ) :
    MapsTo (fun y : Point n ↦ ‖y‖ ^ (v - 1) • y)
      {y | v = 1 ∨ y ≠ 0} {y | v = 1 ∨ y ≠ 0} := by
  intro y hy
  rcases hy with h | h
  · exact Or.inl h
  · exact Or.inr (smul_ne_zero (Real.rpow_pos_of_pos (norm_pos_iff.mpr h) _).ne' h)

/-- Theorem 1.3 (nri:unified), the singleton-orientation instance of
Proposition 7.3(iii). The remaining geometric inputs are explicit here. -/
theorem ambient_singleton (hann : AnnularIncidenceStatement)
    (S : OMinimal) {n : ℕ+} {U : Set (Point n)} (ho : IsOpen U)
    {F : Point n → ℝ} (hF : ContDiffOn ℝ 1 F U) (hf : S.DefScalar U F)
    (hne : S.DefScalar U (-F)) {A : Set (Point n)} (hA : A ⊆ U) (hda : S.DefSet A)
    {M : Point n → Mat n} (hm : MetricValues U M) (hdm : S.DefMatrix U M)
    (hl : LocallyLipschitzOn U M) {I : Set ℝ} (hI : Convex ℝ I)
    {θ : ℝ → Point n} (hθ : ContDiffOn ℝ 1 θ I) (hmap : MapsTo θ I U)
    (hd : ∀ t ∈ I, HasDerivWithinAt θ (metricGradient M F (θ t)) I t)
    {s z : ℝ} (hs : s ∈ interior I) (hz : IsSign z)
    (d : AnnularEnd S (n := n) U M (interior I) θ z) :
    FiniteConvexUnion ((I ∩ θ ⁻¹' A) ∩ {t | 0 ≤ z * (t - s)}) := by
  let D : ∀ w : ({z} : Set ℝ), AnnularEnd S (n := n) U M (interior I) θ w.val :=
    fun w ↦ (mem_singleton_iff.mp w.property).symm ▸ d
  have hsign : ∀ w ∈ ({z} : Set ℝ), IsSign w := by simpa
  have h := hann S n U ho (S.domain hf) (-F) hF.neg hne A hA hda M hl.continuousOn hm
    I hI θ hθ hmap (ambient_flow hd) {z} (singleton_nonempty _) hsign D
  obtain ⟨H, hH, hfin, he⟩ := h.2.2 s hs hdm hl
  refine ⟨H, hfin, fun C hC ↦ (hH C hC).2, ?_⟩
  rw [← he]
  ext t
  simp only [mem_inter_iff, mem_iUnion, mem_singleton_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨ht, _, rfl, _, hts⟩
    exact ⟨ht, hts⟩
  · rintro ⟨ht, hts⟩
    exact ⟨ht, z, rfl, ht.1, hts⟩

#print axioms ambient_flow
#print axioms ambient_chart_range
#print axioms ambient_singleton

end DefinableGradient
