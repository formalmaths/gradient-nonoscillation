module

public import DefinableGradient.ReturnExclusionHessHessian
public import DefinableGradient.ReturnExclusionHessSymmetry
public import DefinableGradient.ReturnExclusionHessMixedMu

/-! # The scaled Hessian tensor on the open cylinder -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion.Hess
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Bands Bands.Separation Polar Levels Choice EnergyBands
open FrameCalc FrameSmooth WithLp Barrier.NoReturn
variable (D : Band)
local notation "m₀" => D.C.m + 1
local notation "J₀" => (Set.prod D.O (Ioo (0 : ℝ) D.radius))
local notation "U₀" => (Cap.pair '' J₀)
local notation "G₀" => D.L.gbar
local notation "B₀" => (fun z : Point m₀ × ℝ ↦ tensor D (Prod.fst z) (Prod.snd z))
local notation "γ₀" => (fun z : Point m₀ × ℝ ↦ deriv (fun r ↦ D.F (Prod.fst z, r)) (Prod.snd z))
local notation "ν₀" => (fun z : Point m₀ × ℝ ↦
  deriv (deriv (fun r ↦ D.F (Prod.fst z, r))) (Prod.snd z))
local notation "μ₀" => (fun z : Point m₀ × ℝ ↦ mixed D (Prod.fst z) (Prod.snd z))
local notation "E₀" => (fun i : Fin m₀ ↦ (EuclideanSpace.single i (1 : ℝ) : Point m₀))
local notation "Γ₀" => Lift.correction D.L.gbar

/-- Proposition 6.8 (prop:return, eq:return-hessian).
Multiply the covariant Hessian by t² and subtract t (∂ₜF) g. -/
theorem tensor_entry (i j : Fin m₀) :
    let f := fun z : Point m₀ × ℝ ↦ tensor D z.1 z.2 i j
    ContinuousOn f J₀ ∧ D.C.S.DefScalar U₀ (f ∘ readPair) := by
  intro f
  obtain ⟨hc, hd⟩ := hessian_data D i j
  obtain ⟨gc, gd⟩ := entry_data D (metric_data D).1 i j
  obtain ⟨dc, dd⟩ := horizontal D (E₀ (Fin.last D.C.m))
  let π := (EuclideanSpace.proj (Fin.last D.C.m) : Point m₀ →L[ℝ] ℝ)
  have tc : ContinuousOn (fun z : Point m₀ × ℝ ↦ Lift.last z.1) J₀ :=
    π.continuous.comp_continuousOn continuousOn_fst
  have td := mixed_radius_def D
  have dd' : D.C.S.DefScalar U₀ (fun x ↦
      fderiv ℝ (fun y ↦ D.F (y, (readPair x).2)) (readPair x).1 (E₀ (Fin.last D.C.m))) :=
    graph_iff.mp dd
  unfold f
  simp only [tensor, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sq,
    Function.comp_def]
  exact ⟨((tc.mul tc).mul hc).sub ((tc.mul dc.continuousOn).mul
    (gc.continuousOn.comp continuousOn_fst (fun _ hz ↦ hz.1))),
    sub_def (mul_def (mul_def td td) hd) (mul_def (mul_def td dd') (cylinder_coeff D gd))⟩

/-- Proposition 6.8 (prop:return, eq:return-hessian).
Joint continuity in the matrix topology and definability in the
coordinate order of Lemma 5.16. -/
theorem tensor_data :
    ContinuousOn B₀ J₀ ∧ Cap.DefGraph D.C.S J₀ (Cap.matrixCoords ∘ B₀) := by
  constructor
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact continuous_matrix (fun i j ↦
      continuousOn_iff_continuous_domRestrict.mp (tensor_entry D i j).1)
  · apply graph_iff.mpr
    apply BandCells.array_def (Nat.succ_pos _) (D.C.S.domain (graph_iff.mp D.regular.2.1))
    intro k
    exact (tensor_entry D (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).2

/-- Proposition 6.8 (prop:return, eq:return-hessian).
Schwarz symmetry of the second derivative and symmetry of the
Koszul expression give symmetry of the covariant Hessian. -/
theorem symmetric_tensor (z : Point m₀ × ℝ) (hz : z ∈ J₀) :
    Symmetric (tensor D z.1 z.2) := by
  obtain ⟨y, s⟩ := z
  obtain ⟨hy, hs⟩ := hz
  change y ∈ D.O at hy
  change s ∈ Ioo 0 D.radius at hs
  have hg := ((Comparison.metric_bounds D.C D.L).1 _ (D.base.2.2 hy).1).1
  have hΓ (a b : Point m₀) : Γ₀ y a b = Γ₀ y b a := by
    unfold Lift.correction
    dsimp only
    congr 1
    ext i
    dsimp only
    rw [derivative_symm D hy a b]
    ring
  have hh : Symmetric (hessian G₀ (fun x ↦ D.F (x, s)) y) := by
    ext i j
    let H := hessian G₀ (fun x ↦ D.F (x, s)) y
    have he (r l : Fin m₀) : ⟪E₀ r, toEuclideanLin H (E₀ l)⟫ = H r l := by
      rw [EuclideanSpace.inner_single_left]
      simp [EuclideanSpace.single, Matrix.mulVec, dotProduct]
    change H i j = H j i
    rw [← he i j, ← he j i]
    unfold H
    rw [entry D hy hs i j, entry D hy hs j i,
      ((slice_smooth D hy hs).isSymmSndFDerivAt (by norm_num)).eq, hΓ]
  unfold Symmetric tensor
  dsimp only
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul, ← hg, ← hh]

#print axioms tensor_entry
#print axioms tensor_data
#print axioms symmetric_tensor

end DefinableGradient.Polar.Exclusion.Hess
