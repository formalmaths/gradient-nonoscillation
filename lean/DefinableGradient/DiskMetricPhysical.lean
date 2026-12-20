module

public import DefinableGradient.DiskMetricShape

/-! # Pulling back the physical metric error by the derivative of θ -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored) {y : Point C.m} {z : Point C.k}

/-- Lemma 3.16(ii) (lem:disk-metric, it:disk:physical), the physical
pullback 𝔐. -/
def physical (y : Point C.m) (z : Point C.k) :=
  let J := pairJac C.Λ y z
  Jᵀ * C.M (C.Λ (y,z)) * J

/-- Lemma 3.16 (lem:disk-metric, eq:disk:physical), chain rule for
the lifted physical point Λ = Φ ∘ θ in ordered coordinates. -/
theorem lambda_derivative (hy : y ∈ C.W) (hz : z ∈ C.D) :
    pairJac C.Λ y z = pairJac C.Φ (C.b (y, z)) (C.a y • z) * T C y z := by
  have hx : (y,z) ∈ C.W ×ˢ C.D := ⟨hy,hz⟩
  have hn := (ProfileJet.lift_regular C).1.mem_nhds hx
  have h₀ := (C.lift.2.2 y hy z hz).2
  have hΦ := (C.chart.1.contDiffAt
    (C.tube.2.1.mem_nhds (C.lift.2.1 hx))).differentiableAt one_ne_zero
  obtain ⟨hθ,hT⟩ := theta_derivative C hy hz
  have hΛ := (hΦ.hasFDerivAt.comp (y,z) hθ.hasFDerivAt).congr_of_eventuallyEq
    (f₁ := C.Λ) (Filter.eventuallyEq_of_mem hn C.physical)
  have hp : DifferentiableAt ℝ C.Φ (C.b (y,z),C.a y • z) := h₀ ▸ hΦ
  apply toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  obtain ⟨⟨c,Z⟩,rfl⟩ := (unpack C.m C.k.val).symm.surjective x
  change toEuclideanLin _ (concatenate c Z) = toEuclideanLin _ (concatenate c Z)
  rw [rectangular_action,T_action C hy hz,pair_action hp,pair_action hΛ.differentiableAt,
    hΛ.fderiv,ContinuousLinearMap.comp_apply,hT,h₀]

/-- Lemma 3.16 (lem:disk-metric, eq:disk:physical), the physical
metric differs from the product metric by Dθᵀ Δ Dθ. -/
theorem physical_difference (hy : y ∈ C.W) (hz : z ∈ C.D) :
    physical C y z - B C y z = (T C y z)ᵀ * delta C y z * T C y z := by
  dsimp only [physical,B,delta]
  rw [lambda_derivative C hy hz,transpose_mul,Matrix.mul_sub,Matrix.sub_mul]
  simp only [Matrix.mul_assoc]

/-- Lemma 3.16 (lem:disk-metric, eq:disk:physical), cancel the width
factor in eq:disk:shape against the scaled transpose bound. -/
theorem physical_error (hy : y ∈ C.W) (hz : z ∈ C.D) (c : Point C.m) (Z : Point C.k)
    {P H F : ℝ} (hp : 0 < P)
    (ht : ‖scale C y * (T C y z)ᵀ‖ ≤ P * (C.a y)⁻¹)
    (he : ‖toEuclideanLin (delta C y z)
      (concatenate (tangent C (y, z) c Z) (normal C (y, z) c Z))‖ ≤ H * (C.a y * F)) :
    ‖toEuclideanLin (scale C y * (physical C y z - B C y z)) (concatenate c Z)‖ ≤ P * H * F := by
  have ha := C.width.2.1 y (C.baseW.1.1 hy)
  rw [physical_difference C hy hz,← Matrix.mul_assoc,← Matrix.mul_assoc,rectangular_action,
    rectangular_action,T_action C hy hz]
  refine (Freezing.action ht _).trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_)
  field_simp

#print axioms physical
#print axioms lambda_derivative
#print axioms physical_difference
#print axioms physical_error

end DefinableGradient.NormalChart.DiskMetric
