module

public import DefinableGradient.DiskRowsProduct

/-! # Scaling after the radial pullback -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskRows
open Matrix OMinimal Formula Minimum DiskMetric

variable (C : Anchored) {y : Point C.m} {R : ℝ}

/-- Lemma 3.17 (lem:disk-rows, eq:disk:product-source), commute
the transpose inclusion with the two normalization factors. -/
theorem proj_scale (y : Point C.m) (v : Point (C.m + C.k.val)) :
    proj C (toEuclideanLin (scale C y) v) =
      ((C.a y)⁻¹ • (proj C v).1, ((C.a y)^2)⁻¹ * (proj C v).2) := by
  obtain ⟨⟨u,w⟩,rfl⟩ := (unpack C.m C.k.val).symm.surjective v
  change proj C (toEuclideanLin (scale C y) (concatenate u w)) =
    ((C.a y)⁻¹ • (proj C (concatenate u w)).1, ((C.a y)^2)⁻¹ * (proj C (concatenate u w)).2)
  rw [scale,DiskMetric.diagonal,map_smul toEuclideanLin,map_smul toEuclideanLin,
    LinearMap.smul_apply,LinearMap.smul_apply,Rotation.act_one,Rotation.act_one,
    proj_cat,proj_cat,real_inner_smul_right]

/-- Lemma 3.17 (lem:disk-rows, eq:disk:aux-end), the norm estimate
for iᵀ in the two components of the conclusion. -/
theorem proj_norm (v : Point (C.m + C.k.val)) :
    ‖(proj C v).1‖ ≤ ‖v‖ ∧ |(proj C v).2| ≤ ‖v‖ := by
  obtain ⟨⟨u,w⟩,rfl⟩ := (unpack C.m C.k.val).symm.surjective v
  change ‖(proj C (concatenate u w)).1‖ ≤ ‖concatenate u w‖ ∧
    |(proj C (concatenate u w)).2| ≤ ‖concatenate u w‖
  rw [proj_cat]
  have hh := abs_real_inner_le_norm C.e w
  rw [Foot.axis_norm C.toDisk,one_mul] at hh
  exact ⟨Fourth.norm_first _ _,hh.trans (chart_second_bound _ _)⟩

/-- Lemma 3.17 (lem:disk-rows, eq:disk:product-source), both
components of the scaled radial error. -/
theorem product_source (hy : y ∈ C.W) (hR : R ∈ C.I) (c : Point C.m) (s : ℝ)
    {P : Set (Point C.m × ℝ)} (ho : IsOpen P) {f : Point C.m × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f P) (hw : C.ζ (y, R) ∈ P)
    (he : let d := fderiv ℝ C.ζ (y, R) (c, s)
          let w := C.ζ (y, R)
          (toEuclideanLin (C.g (C.b (y, R • C.e))) d.1, d.2) =
            (-gradient (fun u ↦ f (u, w.2)) w.1, -deriv (fun r ↦ f (w.1, r)) w.2)) :
    proj C (toEuclideanLin (scale C y * (B C y (R • C.e) - baseline C y))
      (concatenate c (s • C.e))) =
      (-((C.a y)⁻¹ • (toEuclideanLin (C.G y) c + gradient (fun u ↦ f (C.ζ (u, R))) y)),
        -(s + ((C.a y)^2)⁻¹ * deriv (fun r ↦ f (C.ζ (y, r))) R)) := by
  have ha := C.width.2.1 y (C.baseW.1.1 hy)
  rw [rectangular_action,proj_scale,map_sub,LinearMap.sub_apply,map_sub,
    product_pull C hy hR c s ho hf hw he,baseline,DiskMetric.diagonal,
    map_smul toEuclideanLin,LinearMap.smul_apply,Rotation.act_one,proj_cat,
    real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    Foot.axis_norm C.toDisk,one_pow,mul_one]
  apply Prod.ext
  · dsimp only [Prod.fst_sub]
    rw [neg_sub_left,add_comm,smul_neg]
  · dsimp only [Prod.snd_sub]
    field_simp
    ring

#print axioms proj_scale
#print axioms proj_norm
#print axioms product_source

end DefinableGradient.NormalChart.DiskRows
