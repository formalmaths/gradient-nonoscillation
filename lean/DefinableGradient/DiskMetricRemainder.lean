module

public import DefinableGradient.DiskMetricDiagonal
public import DefinableGradient.Rotation

/-! # The four matrices in the metric expansion -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:remainder), 𝒜(y). -/
def A (y : Point C.m) : Mat ((dim C.m C.k).val + C.k.val) :=
  diskDiag (C.M (C.P y)) (1 : Mat C.k)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:remainder), 𝒬(y,z). -/
def Q (y : Point C.m) (z : Point C.k) :
    Matrix (Fin ((dim C.m C.k).val + C.k.val)) (Fin C.m) ℝ :=
  (NormalChart.columns (jacobian C.P y)ᵀ (0 : Matrix (Fin C.m) (Fin C.k) ℝ))ᵀ +
    vecMulVec (v C (y,z)).ofLp (gradient C.a y).ofLp

/-- Lemma 3.16 (lem:disk-metric, eq:disk:remainder), 𝔖(y,z), the
specified linear combination of Hessian matrices. -/
def S (y : Point C.m) (z : Point C.k) : Mat C.m :=
  gamma C (y,z) • jacobian (gradient C.a) y -
    ∑ μ : Fin (dim C.m C.k),
      (chartAction (C.M (C.P y)) (w C (y,z))) μ •
        jacobian (gradient (fun x ↦ C.P x μ)) y

/-- Lemma 3.16 (lem:disk-metric, eq:disk:remainder), 𝔕(y,z) specified
by its linear action on ν. The differentiated coefficient is 𝓜. -/
def R (y : Point C.m) (z : Point C.k) : Mat C.m :=
  let p := w C (y,z)
  let T : Point C.m →ₗ[ℝ] Point (dim C.m C.k) :=
    { toFun := fun ν ↦ chartAction (fderiv ℝ C.𝓜 y ν) p
      map_add' := by intro u v; rw [map_add,map_add]; rfl
      map_smul' := by
        intro r u
        rw [map_smul,map_smul,RingHom.id_apply]
        rfl }
  toEuclideanLin.symm
    { toFun := fun ν ↦ - chartAction (jacobian C.P y)ᵀ (T ν) -
        ((2 : ℝ)⁻¹ * ⟪p,T ν⟫) • gradient C.a y
      map_add' := by
        intro u v
        simp only [map_add,inner_add_right,mul_add,add_smul]
        abel
      map_smul' := by
        intro r u
        simp only [map_smul,real_inner_smul_right,RingHom.id_apply,
          smul_sub,smul_neg,smul_smul]
        rw [mul_left_comm] }

/-- Lemma 3.16 (lem:disk-metric, eq:disk:remainder), formula for 𝔕ν. -/
theorem R_apply (y : Point C.m) (z : Point C.k) (ν : Point C.m) :
    let p := w C (y,z)
    let q := chartAction (fderiv ℝ C.𝓜 y ν) p
    toEuclideanLin (R C y z) ν =
      -chartAction (jacobian C.P y)ᵀ q - ((2 : ℝ)⁻¹ * ⟪p,q⟫) • gradient C.a y := by
  dsimp only [R]
  rw [LinearEquiv.apply_symm_apply]
  rfl

#print axioms A
#print axioms Q
#print axioms S
#print axioms R
#print axioms R_apply

end DefinableGradient.NormalChart.DiskMetric
