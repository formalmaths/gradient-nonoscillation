module

public import DefinableGradient.CapObserveMetric
public import DefinableGradient.CapObserveRadius

/-! # Derivatives on a band and comparison at equal energies -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Control

/-- Lemma 5.8 (lem:cap-controls). Derivatives on a band and comparison
at equal energies. The observation and the open member are fixed before
the testing cylinder, the scalar functions and the continuous lift. -/
theorem controls_original : ControlsStatement := by
  intro B ζ hz
  obtain ⟨V,hv,ho,hs,_,n,j,r,γ,_,hj,he,h⟩ := observation B
  obtain ⟨U,hu,huo,hsub,hj',hsmall⟩ := small_observation B (n := n) hv ho hj hz
  refine ⟨U,hu,huo,hsub.trans hs,n,j,hj',?_⟩
  intro W _ hw a _ _ O u θ L hc _ _ y hy s ht v h₀ _ hθ hcov
  have hyV := hsub hy.1
  have hyO := hs hyV
  have hy' := (B.base.2.2 hyO).1
  have ha := (Polar.Comparison.radius_data B.C B.L).2.1 y hy'
  let l := fun b ↦ ‖toEuclideanLin (L y) b‖
  let R := fun b ↦ min (ζ * ‖b‖) (B.K₁ * l b)
  have hlift (b) :
      B.L.a y * max (B.Γ y s b) (2 * B.C.H * ∑ i, ‖fderiv ℝ (γ i) y b‖) ≤ R b := by
    obtain ⟨i,h₁,h₂⟩ := h y hyV s ht b
    exact lifted B (n := n) (j := j) hy' (norm_nonneg _) (hsmall y hy.1)
      ⟨i,h₁.trans h₂⟩ (hcov b).2
  have hp (b) := level_bound B hy' γ (he y hyV) b (R := R b)
    ((mul_le_mul_of_nonneg_left (le_max_right _ _) ha.le).trans (hlift b))
  refine ⟨(mul_le_mul_of_nonneg_left (le_max_left _ _) ha.le).trans (hlift v),
    radius_bound B hw hc hy.2 hy' h₀ hθ (hcov v).1,hp v,?_⟩
  intro z hZ hf
  have hm (b) := limit_bound B hyO ht hZ hf b (R := R b)
    (by unfold R l Sections.K₁; positivity) (hp b z hZ.2)
  obtain ⟨hk,hm₁,hm₂⟩ := metric_finish B hy' (B.vec y z - B.V (y,s))
    (p := ‖B.L.p (y,z)‖ + ‖B.P (y,s)‖) (by positivity) hz (L y) hm
  exact ⟨hm₁.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hz.le hk)
    (by positivity)),hm₂ v⟩

#print axioms controls_original

end DefinableGradient.Bands
