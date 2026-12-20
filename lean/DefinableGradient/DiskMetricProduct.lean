module

public import DefinableGradient.DiskMetricOrthogonal

/-! # The metric product on the two slices -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored) {y : Point C.m} {z : Point C.k}

/-- Lemma 3.16 (lem:disk-metric, eq:disk:orthogonal), regularity
needed for differentiating the energy equation on both slices. -/
theorem lifted_regular :
    ContDiffOn ℝ 2 (gamma C) (C.W ×ˢ C.D) ∧ ContDiffOn ℝ 2 (v C) (C.W ×ˢ C.D) := by
  have hy : MapsTo Prod.fst (C.W ×ˢ C.D) C.U := fun _ h ↦ C.baseW.1.1 h.1
  have hz : ContDiffOn ℝ 2 Prod.snd (C.W ×ˢ C.D) := contDiffOn_snd
  have hw := (smooth C).1
  have hm := (chartAction.contDiff.comp_contDiffOn (C.smoothM.comp contDiffOn_fst hy)).clm_apply hw
  have hg := (contDiffOn_const (c := (2 : ℝ)⁻¹)).mul
    (((contDiffOn_const (c := (1 : ℝ))).sub (hz.norm_sq (𝕜 := ℝ))).sub (hw.inner ℝ hm))
  exact ⟨hg.congr (fun _ hx ↦ (branch C hx.1 hx.2).2),
    (unpack _ _).symm.contDiff.comp_contDiffOn (hw.prodMk hz)⟩

/-- Lemma 3.16 (lem:disk-metric, eq:disk:orthogonal), symmetry of 𝒜. -/
theorem A_symm (hy : y ∈ C.U) (s t : Point ((dim C.m C.k).val + C.k.val)) :
    ⟪s,toEuclideanLin (A C y) t⟫ = ⟪t,toEuclideanLin (A C y) s⟫ := by
  obtain ⟨⟨p,q⟩,rfl⟩ := (unpack (dim C.m C.k).val C.k.val).symm.surjective s
  obtain ⟨⟨r,u⟩,rfl⟩ := (unpack (dim C.m C.k).val C.k.val).symm.surjective t
  change ⟪concatenate p q,toEuclideanLin (A C y) (concatenate r u)⟫ =
    ⟪concatenate r u,toEuclideanLin (A C y) (concatenate p q)⟫
  rw [A,diagonal,diagonal,Rotation.act_one,Rotation.act_one,Barrier.inner_concat,
    Barrier.inner_concat,real_inner_comm q u]
  exact congrArg (· + ⟪q,u⟫) (Freezing.symmetric C.toNormal hy p r)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:cancel), the two terms of
𝒬ᵀ𝒜 acting on an arbitrary pair. -/
theorem Q_transpose (r : Point (dim C.m C.k)) (u : Point C.k) :
    toEuclideanLin ((Q C y z)ᵀ * A C y) (concatenate r u) =
      toEuclideanLin (jacobian C.P y)ᵀ (toEuclideanLin (C.M (C.P y)) r) +
      ⟪v C (y,z),toEuclideanLin (A C y) (concatenate r u)⟫ • gradient C.a y := by
  rw [rectangular_action,Q,transpose_add,transpose_transpose,transpose_vecMulVec,
    map_add toEuclideanLin,LinearMap.add_apply]
  refine congrArg₂ (· + ·) ?_ (Foot.tensor_action _ _ _)
  rw [A,diagonal,columns_action,map_zero,LinearMap.zero_apply,add_zero]

#print axioms lifted_regular
#print axioms A_symm
#print axioms Q_transpose

end DefinableGradient.NormalChart.DiskMetric
