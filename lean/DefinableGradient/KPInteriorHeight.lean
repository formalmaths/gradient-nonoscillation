module

public import DefinableGradient.KPCells

/-! # Relative differential estimates for L-regular cells -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace DefinableGradient.KP

variable {m : ℕ} {E W : Set (Point m)} {f : Point m → ℝ} {C : ℝ≥0}

/-- Lemma 2.37 (pre:cover), external KP input. On an open domain the local
secant bound controls the norm of the differential. -/
theorem Height.of_open_local (ho : IsOpen E) (hf : ContDiffOn ℝ 1 f E)
    (hl : Cover.LocalBound E f C) : Height C E f := by
  refine ⟨hf, ?_⟩
  intro x hx
  have hd := (hf.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds hx)
  refine ⟨_, hd.hasFDerivAt.hasFDerivWithinAt, norm_fderiv_le_of_lip' ℝ C.coe_nonneg ?_⟩
  simpa only [Real.norm_eq_abs, nhdsWithin_eq_nhds.mpr (ho.mem_nhds hx)] using hl x hx

/-- Lemma 2.37 (pre:cover), external KP input. Restriction to a base
piece preserves the same differential bound. -/
theorem Height.restrict (h : Height C E f) (hs : W ⊆ E) : Height C W f := by
  refine ⟨h.1.mono hs, ?_⟩
  intro x hx
  obtain ⟨D,hd,hc⟩ := h.2 x (hs hx)
  exact ⟨D,hd.mono hs,hc⟩

/-- Lemma 2.37 (pre:cover), external KP input. A change of orthonormal
base coordinates preserves the bound on the relative differential. -/
theorem Height.rotate (h : Height C E f) (R : Point m ≃ₗᵢ[ℝ] Point m) :
    Height C (R '' E) (f ∘ R.symm) := by
  have hs : MapsTo R.symm (R '' E) E := by
    rintro _ ⟨x,hx,rfl⟩
    rwa [R.symm_apply_apply]
  let L := R.symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨h.1.comp L.contDiff.contDiffOn hs, ?_⟩
  intro x hx
  obtain ⟨D,hd,hc⟩ := h.2 _ (hs hx)
  refine ⟨D.comp L,hd.comp x L.hasFDerivAt.hasFDerivWithinAt hs, ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg
  intro v
  have hl : ‖L v‖ = ‖v‖ := R.symm.norm_map v
  simpa only [ContinuousLinearMap.comp_apply, hl] using D.le_of_opNorm_le hc (L v)

#print axioms Height.of_open_local
#print axioms Height.restrict
#print axioms Height.rotate

end DefinableGradient.KP
