module

public import DefinableGradient.CapDetectLabelIdentity

/-! # Joint derivatives on the product of the base and the label -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Separation
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar Levels Choice EnergyBands

variable {m : ℕ} {S : OMinimal} {J : Set (Point m × ℝ)} {H : Point m × ℝ → ℝ}

/-- Lemma 5.19 (nri:separator, eq:cap-mixed). Definability is unchanged
by replacing the scalar function by another agreeing on its domain. -/
theorem graph_congr {K : Point m × ℝ → ℝ} (hd : Cap.DefGraph S J (singletonCoord ∘ H))
    (he : EqOn K H J) : Cap.DefGraph S J (singletonCoord ∘ K) := by
  unfold Cap.DefGraph at hd ⊢
  refine Eq.mp (congrArg S.DefSet (image_congr ?_)) hd
  exact fun z hz ↦ congrArg (fun t ↦ concatenate (Cap.pair z) (singletonCoord t)) (he hz).symm

/-- Lemma 5.19 (nri:separator, eq:cap-mixed and eq:cap-hessian).
A fixed directional derivative of a definable C¹ scalar function on an open
product chart is definable in the same concatenated coordinates. -/
theorem partial_def (ho : IsOpen J) (hc : ContDiffOn ℝ 1 H J)
    (hd : Cap.DefGraph S J (singletonCoord ∘ H)) (p : Point m × ℝ) :
    Cap.DefGraph S J (singletonCoord ∘ (fun z ↦ fderiv ℝ H z p)) := by
  let T := Cover.patchSplit m
  let Q := Cap.pair '' J
  have hQ : IsOpen Q := (splitHomeo m).isOpenMap _ ho
  have ht : MapsTo T Q J := by
    rintro _ ⟨z,hz,rfl⟩
    exact (show T (Cap.pair z) = z from T.apply_symm_apply z).symm ▸ hz
  have hg : S.DefScalar Q (H ∘ T) := graph_iff.mp hd
  have hf := Unary.direction_def hQ hg (hc.comp T.contDiff.contDiffOn ht) (T.symm p)
  apply graph_iff.mpr
  change S.DefScalar Q (fun x ↦ fderiv ℝ H (T x) p)
  unfold DefScalar DefMap at hf ⊢
  refine Eq.mp (congrArg S.DefSet (image_congr ?_)) hf
  intro x hx
  have hh := (hc.contDiffAt (ho.mem_nhds (ht hx))).differentiableAt one_ne_zero
  have he : fderiv ℝ (H ∘ T) x (T.symm p) = fderiv ℝ H (T x) p := by
    rw [(hh.hasFDerivAt.comp x T.hasFDerivAt).fderiv]
    exact congrArg (fderiv ℝ H (T x)) (T.apply_symm_apply p)
  exact congrArg (fun t ↦ concatenate x (singletonCoord t)) he

#print axioms graph_congr
#print axioms partial_def

end DefinableGradient.Bands.Separation
