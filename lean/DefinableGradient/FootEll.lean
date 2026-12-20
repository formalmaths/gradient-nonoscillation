module

public import DefinableGradient.FootVarphi
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Physical displacement held fixed -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ψ : Point C.m × Point C.k → Point C.m)

/-- Lemma 3.13 (nri:glorder:dual), the domain Y. -/
def tube (W : Set (Point C.m)) :=
  {x : Point C.m × Point C.k | x.1 ∈ W ∧ ‖x.2‖ < (C.K + 2) * C.a x.1}

/-- Lemma 3.13 (nri:glorder:dual), the base coordinate l at
fixed physical normal displacement, used on Y. -/
def ell (x : Point C.m × Point C.k) :=
  phi C ψ (x.1, (C.a x.1)⁻¹ • x.2)

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:fixed), regularity of φ. -/
theorem phi_regular {W : Set (Point C.m)} (hw : W ⊆ C.U)
    (hc : ContDiffOn ℝ 2 ψ (W ×ˢ enlarged C)) :
    ContDiffOn ℝ 2 (phi C ψ) (W ×ˢ enlarged C) :=
  contDiffOn_fst.add (((C.width.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp
    contDiffOn_fst (show MapsTo Prod.fst (W ×ˢ enlarged C) C.U from fun _ hx ↦ hw hx.1)).smul hc)

/-- Lemma 3.13 (nri:glorder:dual). Differentiate while
holding v = a(y)z fixed, with the width in the argument varying. -/
theorem ell_derivative {y} (hy : y ∈ C.U) {z : Point C.k}
    (hp : DifferentiableAt ℝ (phi C ψ) (y, z)) :
    fderiv ℝ (fun x ↦ ell C ψ (x, C.a y • z)) y =
      fderiv ℝ (fun x ↦ phi C ψ (x, z)) y -
        (C.a y)⁻¹ • (fderiv ℝ C.a y).smulRight
          (fderiv ℝ (fun r ↦ phi C ψ (y, r)) z z) := by
  have ha := C.width.2.1 _ hy
  have hd := (C.width.1.contDiffAt (C.base.1.mem_nhds hy)).differentiableAt (by norm_num)
  let g := fun x ↦ (C.a x)⁻¹ • (C.a y • z)
  have hg : g y = z := inv_smul_smul₀ ha.ne' _
  have h := ((hasDerivAt_inv ha.ne').comp_hasFDerivAt y hd.hasFDerivAt).smul_const (C.a y • z)
  have h' : HasFDerivAt g (-((C.a y)⁻¹ • (fderiv ℝ C.a y).smulRight z)) y := by
    refine h.congr_fderiv ?_
    ext1 v
    change (-(C.a y ^ 2)⁻¹ * fderiv ℝ C.a y v) • C.a y • z =
      -((C.a y)⁻¹ • fderiv ℝ C.a y v • z)
    rw [smul_smul,smul_smul,← neg_smul]
    congr 1
    field_simp
  have h₁ := hp.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk (hasFDerivAt_const z y))
  have h₂ := hp.hasFDerivAt.comp z ((hasFDerivAt_const y z).prodMk (hasFDerivAt_id z))
  have hp' : DifferentiableAt ℝ (phi C ψ) (y,g y) := hg.symm ▸ hp
  have h₃ := hp'.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk h')
  ext1 v
  let L := fderiv ℝ (phi C ψ) (y,z)
  have hY : fderiv ℝ (fun x ↦ phi C ψ (x,z)) y v = L (v,0) := DFunLike.congr_fun h₁.fderiv _
  have hZ : fderiv ℝ (fun r ↦ phi C ψ (y,r)) z z = L (0,z) := DFunLike.congr_fun h₂.fderiv _
  let b := fderiv ℝ C.a y v
  have hV : fderiv ℝ (fun x ↦ ell C ψ (x,C.a y • z)) y v =
      fderiv ℝ (phi C ψ) (y,g y) (v,-((C.a y)⁻¹ • b • z)) := DFunLike.congr_fun h₃.fderiv _
  change _ = fderiv ℝ (fun x ↦ phi C ψ (x,z)) y v -
    (C.a y)⁻¹ • b • (fderiv ℝ (fun r ↦ phi C ψ (y,r)) z z)
  rw [hV,hg,hY,hZ,← map_smul,← map_smul,← map_sub]
  simp [L,b]

#print axioms phi_regular
#print axioms ell_derivative

end DefinableGradient.NormalChart.Foot
