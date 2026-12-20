module

public import DefinableGradient.DiskRowsDet

/-! # The radial pullback as a bilinear form -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskRows
open Matrix OMinimal Formula Minimum DiskMetric

/-- Lemma 3.17 (lem:disk-rows, eq:disk:product-source), the Euclidean
pairing with the gradient in base and scalar coordinates. -/
theorem split_derivative {m : ℕ} {f : Point m × ℝ → ℝ} {w : Point m × ℝ}
    (hd : DifferentiableAt ℝ f w) (x : Point m × ℝ) :
    fderiv ℝ f w x = ⟪x.1,gradient (fun u ↦ f (u,w.2)) w.1⟫ +
      x.2 * deriv (fun r ↦ f (w.1,r)) w.2 := by
  obtain ⟨y,R⟩ := w
  obtain ⟨b,t⟩ := x
  have h₁ := hd.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk (hasFDerivAt_const R y))
  have h₂ := hd.hasFDerivAt.comp R ((hasFDerivAt_const y R).prodMk (hasFDerivAt_id R))
  have hY : fderiv ℝ (fun u ↦ f (u,R)) y b = fderiv ℝ f (y,R) (b,0) :=
    DFunLike.congr_fun h₁.fderiv _
  have hR : fderiv ℝ (fun r ↦ f (y,r)) R t = fderiv ℝ f (y,R) (0,t) :=
    DFunLike.congr_fun h₂.fderiv _
  rw [fderiv_eq_smul_deriv,smul_eq_mul] at hR
  dsimp only
  rw [real_inner_comm _ b,inner_gradient_left,hY,hR,← map_add]
  simp

variable (C : Anchored) {y : Point C.m} {R : ℝ}

/-- Lemma 3.17 (lem:disk-rows, eq:disk:radial-pull), the matrix T
on vectors in the image of i. -/
theorem T_radial (hy : y ∈ C.W) (hR : R ∈ C.I) (x : Point C.m × ℝ) :
    let d := fderiv ℝ C.ζ (y, R) x
    toEuclideanLin (T C y (R • C.e)) (concatenate x.1 (x.2 • C.e)) =
      concatenate d.1 (d.2 • C.e) := by
  have hz := in_disk C hR
  have he := (radial_lift C hy hR).2 x
  change fderiv ℝ C.θ (y,R • C.e) (x.1,x.2 • C.e) = _ at he
  rw [(theta_derivative C hy hz).2] at he
  rw [T_action C hy hz]
  exact congrArg (unpack C.m C.k.val).symm he

/-- Lemma 3.17 (lem:disk-rows, eq:disk:radial-pull), the identity
iᵀ 𝔅 i = Dζᵀ Y Dζ tested on two arbitrary vectors. -/
theorem radial_pull (hy : y ∈ C.W) (hR : R ∈ C.I) (x v : Point C.m × ℝ) :
    let d := fderiv ℝ C.ζ (y, R)
    ⟪concatenate v.1 (v.2 • C.e),toEuclideanLin (B C y (R • C.e))
      (concatenate x.1 (x.2 • C.e))⟫ =
      ⟪(d v).1,toEuclideanLin (C.g (C.b (y, R • C.e))) (d x).1⟫ + (d v).2 * (d x).2 := by
  dsimp only [B]
  rw [← frame_gram_form,T_radial C hy hR,T_radial C hy hR,DiskMetric.diagonal,
    Rotation.act_one,Barrier.inner_concat,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,Foot.axis_norm C.toDisk,one_pow,mul_one]

#print axioms split_derivative
#print axioms T_radial
#print axioms radial_pull

end DefinableGradient.NormalChart.DiskRows
