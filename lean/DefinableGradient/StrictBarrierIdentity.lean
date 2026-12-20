module

public import DefinableGradient.StrictBarrierSource

/-! # The contact identity and final strict inequality -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.StrictBarrier
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Reserve) {M θ : ℝ} {e f : Point C.m × ℝ → ℝ}
  {σ : Point C.m × ℝ → Point C.k} {z : Point C.m × Point C.k} {v : ℝ}

/-- Theorem 3.30 (nri:tilted:strict, eq:strict-identity).
The projection is symmetric and fixes Z. Split DH into its two partial
derivatives and apply the horizontal chain identity. -/
theorem identity (hz : z ∈ C.visits C.V) (he : C.H z = e (z.1, v))
    (hc : Chain C.toProfile e σ z.1 v (e (z.1, v))) :
    contact C.toComparison e z v =
      -C.Q z - C.a z.1 * ⟪C.Astar (z.1, e (z.1, v)), fderiv ℝ (fun x ↦ σ (x, v)) z.1 (C.Y z)⟫ := by
  obtain ⟨hd,_,hu,_⟩ := WorkSquare.actual C hz he.symm
  obtain ⟨_,hb,_,hq⟩ := C.square _ hz _ he.symm
  have ha := C.width.2.1 _ hu
  have ht := C.tangent z hd
  obtain ⟨hx,hA⟩ := C.derivatives _ hd
  rw [C.restricted] at hd
  have hH : DifferentiableAt ℝ C.H (z.1,z.2) :=
    (C.energy.1.contDiffAt (C.domain.2.1.mem_nhds hd.1)).differentiableAt one_ne_zero
  have hp : (C.proj z.2)ᵀ = C.proj z.2 := by
    rcases C.projection with h | h
    · rw [h _ hd.2.2,transpose_one]
    · rw [(h _ hd.2.2).2,transpose_sub,transpose_one]
      congr 1
      ext i j
      exact mul_comm _ _
  have hZ : fderiv ℝ (fun u ↦ C.H (z.1,u)) z.2 (C.Z z) =
      C.a z.1 * ⟪C.A z,C.Z z⟫ := by
    rw [← inner_gradient_left,hA,← real_inner_smul_left,smul_inv_smul₀ ha.ne',
      ← DiskMetric.pair_transpose,hp,ht]
  have hJ : toEuclideanLin (jacobian (fun x ↦ σ (x, v)) z.1) (C.Y z) =
      fderiv ℝ (fun x ↦ σ (x, v)) z.1 (C.Y z) := by
    simp only [jacobian,LinearEquiv.apply_symm_apply,ContinuousLinearMap.coe_coe]
  have hσ := hc.2.2
  let A := C.Astar (z.1,e (z.1,v))
  have hh : fderiv ℝ (fun y ↦ e (y,v)) z.1 (C.Y z) =
      ⟪C.qstar (z.1,e (z.1,v)),C.Y z⟫ +
        C.a z.1 * ⟪A,fderiv ℝ (fun x ↦ σ (x, v)) z.1 (C.Y z)⟫ := by
    rw [← inner_gradient_left,hσ,inner_add_left,real_inner_smul_left,
      real_inner_comm (C.Y z) (toEuclideanLin _ _),
      DiskMetric.pair_transpose,hJ,real_inner_comm _ A]
  unfold contact
  rw [DiskMetric.direction hH,hZ,hh,← inner_gradient_left,← hx,hq,hb,inner_sub_left]
  unfold A
  ring

/-- Theorem 3.30 (nri:tilted:strict, eq:strict-contact), the final
Cauchy–Schwarz estimate and strict sign. -/
theorem negative {B : ℝ} (hB : 1 ≤ B) (ha : 0 < C.a z.1)
    (hp : 0 ≤ C.p z) (hA : 0 < ‖C.Astar (z.1, e (z.1, v))‖)
    (hs : ‖C.Astar (z.1, e (z.1, v))‖ ≤ C.sq z)
    (hr : B * C.a z.1 * (C.p z + ‖fderiv ℝ (fun x ↦ σ (x, v)) z.1 (C.Y z)‖) ≤ C.sq z / 16)
    (hq : 3 * C.sq z ^ 2 / 8 ≤ C.Q z)
    (hid : contact C.toComparison e z v =
      -C.Q z - C.a z.1 * ⟪C.Astar (z.1, e (z.1, v)), fderiv ℝ (fun x ↦ σ (x, v)) z.1 (C.Y z)⟫) :
    contact C.toComparison e z v ≤ -(C.sq z)^2 / 4 ∧ -(C.sq z)^2 / 4 < 0 := by
  let w := fderiv ℝ (fun x ↦ σ (x, v)) z.1 (C.Y z)
  let A := C.Astar (z.1,e (z.1,v))
  have hpos := hA.trans_le hs
  have h1 : C.a z.1 * ‖w‖ ≤ C.sq z / 16 :=
    (mul_le_mul (le_mul_of_one_le_left ha.le hB) (le_add_of_nonneg_left hp)
      (norm_nonneg _) (by positivity)).trans hr
  have h2 : C.a z.1 * (-⟪A,w⟫) ≤ C.sq z * (C.sq z / 16) := by
    calc
      _ ≤ C.a z.1 * (‖A‖ * ‖w‖) := mul_le_mul_of_nonneg_left
        ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)) ha.le
      _ = ‖A‖ * (C.a z.1 * ‖w‖) := by ring
      _ ≤ _ := mul_le_mul hs h1 (by positivity) hpos.le
  rw [hid]
  unfold A w at h2
  constructor <;> nlinarith [sq_pos_of_pos hpos]

#print axioms identity
#print axioms negative

end DefinableGradient.Levels.StrictBarrier
