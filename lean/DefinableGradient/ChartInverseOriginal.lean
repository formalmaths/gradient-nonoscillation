module

public import DefinableGradient.ChartNeumann
public import DefinableGradient.InverseBranch
public import DefinableGradient.InverseGraph
public import DefinableGradient.InverseRegular
public import DefinableGradient.InverseCollar
import DefinableGradient.GraphLift
import Mathlib.Tactic.Choose

/-! # Inversion on the prescribed variable neighborhood -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.NormalChart
open Formula Minimum OMinimal


/-- The Neumann inverse gives a nonzero determinant for the original derivative. -/
theorem chart_det_of_unit {n : ℕ} {D : Point n →L[ℝ] Point n} (hd : IsUnit D) :
    LinearMap.det D.toLinearMap ≠ 0 := by
  obtain ⟨B,h₁,h₂⟩ := isUnit_iff_exists.mp hd
  have hunit : IsUnit D.toLinearMap := isUnit_iff_exists.mpr ⟨B.toLinearMap,
    congrArg (fun T : Point n →L[ℝ] Point n ↦ T.toLinearMap) h₁,
    congrArg (fun T : Point n →L[ℝ] Point n ↦ T.toLinearMap) h₂⟩
  exact (LinearMap.isUnit_det _ hunit).ne_zero

/-- Lemma 2.45 (nri:s2:inverse). The Newton fixed point
lies strictly inside the chart ball, where the Neumann series certifies
its nonsingular derivative. The local inverse theorem gives its regularity. -/
theorem chart_inverse_original : InverseStatement := by
  intro 𝓢 m p k H δ U h N P S Φ hb hd hδ hU a τ η ha ht he V hv hV
  have hpt := hb.branch_at hδ hU a τ ha ht hV
  choose! Y hbranch _ hinLinear hinQuadratic using hpt
  have hY : ∀ u ∈ U, ∀ y : Point k, concatenate u y ∈ V → ∀ q : Point m × Point k,
      Y (concatenate u y) = q ↔ q.1 ∈ U ∧ ‖joint q - concatenate u (0 : Point k)‖ <
        a * δ u ∧ Φ q = concatenate u y := by
    intro u _ y hy q
    simpa only [fstCoord_concat] using hbranch _ hy q
  have hdet (z) (hz : z ∈ V) :
      LinearMap.det (fderiv ℝ (Φ ∘ unpack m k.val) (joint (Y z))).toLinearMap ≠ 0 := by
    obtain ⟨u,hu,y,_,rfl⟩ := hv hz
    have hclose := ((hY u hu y hz (Y (concatenate u y))).mp rfl).2.1
    apply chart_det_of_unit (hb.neumann_on_ball hδ hU u hu _ _)
    simpa only [ha] using hclose.le
  have hin (z) (hz : z ∈ V) :
      Function.Injective (fderiv ℝ (Φ ∘ unpack m k.val) (joint (Y z))) := by
    have hu := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hdet z hz))
    exact LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot _).mp hu)
  refine ⟨Y,hb.inverse_def hd hU a τ hV hY,hb.inverse_regular hδ hU a hv hY hin,?_,?_,?_,
    hb.inverse_collar hδ hU a τ η ha ht he hV hY⟩
  · intro z hz
    exact ⟨((hbranch z hz _).mp rfl).1,mem_univ _⟩
  · intro z hz
    exact ((hbranch z hz _).mp rfl).2.2
  · intro u hu w z hz heq
    have hbase : fstCoord m k.val z = u := by
      rw [heq, hb.graph u hu, GraphLift.cat_add, fstCoord_concat, add_zero]
    have herr : z - P u = concatenate (0 : Point m) w := by rw [heq, add_sub_cancel_left]
    have hl := hinLinear z hz
    have hq := hinQuadratic z hz
    rw [hbase,herr,vertical_norm] at hl hq
    exact ⟨hl,hq⟩

#print axioms chart_det_of_unit
#print axioms chart_inverse_original
end DefinableGradient.NormalChart
