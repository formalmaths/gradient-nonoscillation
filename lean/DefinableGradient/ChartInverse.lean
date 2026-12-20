module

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


/-- Lemma 2.45 (nri:s2:inverse).
The Newton map gives the strict branch and both error estimates. Injectivity
of the derivative follows directly from the half-norm bound, which suffices
in finite dimension in place of the Neumann series argument. -/
theorem chart_inverse : InverseStatement := by
  intro 𝓢 m p k H δ U h N P S Φ hb hd hδ hU a τ η ha ht he V hv hV
  have hpt := hb.branch_at hδ hU a τ ha ht hV
  choose! Y hbranch hin hlin hquad using hpt
  have hY : ∀ u ∈ U, ∀ y : Point k, concatenate u y ∈ V → ∀ q : Point m × Point k,
      Y (concatenate u y) = q ↔ q.1 ∈ U ∧ ‖joint q - concatenate u (0 : Point k)‖ <
        a * δ u ∧ Φ q = concatenate u y := by
    intro u _ y hy q
    simpa only [fstCoord_concat] using hbranch _ hy q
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
    have hl := hlin z hz
    have hq := hquad z hz
    rw [hbase,herr,vertical_norm] at hl hq
    exact ⟨hl,hq⟩

#print axioms chart_inverse
end DefinableGradient.NormalChart
