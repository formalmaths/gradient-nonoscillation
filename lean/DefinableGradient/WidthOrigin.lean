module

public import DefinableGradient.WidthFrame

/-!
# The limit of the graph position

Lemma 3.6(i) and the application in Theorem 2.22 (eq:return-origin).
-/

@[expose] public section
noncomputable section
open Set
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.NormalChart
open Time

/-- Lemma 3.6(i) (lem:width-restriction). Subtract the vanishing normal
correction from the original trajectory along the visiting times. -/
theorem width_origin : WidthOriginStatement := by
  intro C hm h0 δ H η hH hc hN
  exact origin_of_normal_vanishing C (C.frame_vanish hm h0 hH hc hN)

#print axioms width_origin

end DefinableGradient.NormalChart

namespace DefinableGradient.BlockRanks.ReducedChart
open NormalChart Time

/-- Theorem 2.22 (nri:block), eq:return-origin, with Lemma 3.6(i)
discharged and the zero-dimensional base treated separately. -/
theorem origin_direct (C : ReducedChart)
    {𝓙 : Set ℝ} {B : ℝ → Point C.m} {n : ℝ → Point C.k}
    (hJ : 𝓙 ∈ C.chart.𝓓) (he : 𝓙 = C.J ∩ (C.chart.R ∘ C.x) ⁻¹' C.chart.V)
    (hc : ContDiffOn ℝ 1 (fun t ↦ (B t, n t)) 𝓙)
    (ht : MapsTo (fun t ↦ (B t, n t)) 𝓙 C.chart.T)
    (hi : ∀ t ∈ 𝓙, (B t, n t) = C.chart.invΦ (C.chart.R (C.x t)))
    (htype : CompleteOpenType C.S C.J C.chart.𝓓 𝓙 B)
    (hclear : Clearance C.S C.chart.𝓓 𝓙 B (fun t ↦ ‖n t‖))
    (hvan : HasLimit C.chart.𝓓 𝓙 (fun t ↦ concatenate (B t) (n t)) 0) :
    HasLimit C.chart.𝓓 𝓙 (C.chart.P ∘ B) 0 :=
  C.origin_of_width width_origin hJ he hc ht hi htype hclear hvan

#print axioms origin_direct

end DefinableGradient.BlockRanks.ReducedChart
