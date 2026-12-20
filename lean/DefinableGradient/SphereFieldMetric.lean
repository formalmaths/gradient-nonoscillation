module

public import DefinableGradient.SphereFieldPacket
public import DefinableGradient.DiskMetricDiagonal
public import DefinableGradient.FrameRegular
public import DefinableGradient.Coercive

/-! # Regularity of the polar metric -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Comparison
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {n : ℕ} {u : Point n → Point (C.m + 1)} {z : Point n → Point C.k}
  {p : Point (C.m + 1) × Point C.k}

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-metric). Recover
the block matrix from its prescribed action on every vector. -/
theorem diagonal_eq {y} (hy : y ∈ C.polarDomain) :
    L.gbar y = diskDiag (C.g (fstCoord C.m 1 y)) (1 : Mat 1) := by
  apply Matrix.toEuclideanLin.injective
  ext1 x
  obtain ⟨⟨w,s⟩,rfl⟩ := (splitHomeo C.m).surjective x
  change toEuclideanLin _ (concatenate w (singletonCoord s)) =
    toEuclideanLin _ (concatenate w (singletonCoord s))
  rw [L.metric _ hy,DiskMetric.diagonal,Rotation.act_one]

/-- Lemma 4.7 (lem:sphere-field, it:sphere-data). The pullback
metric uses one derivative of P and only the restriction M ∘ P. -/
theorem base_metric : ContDiffOn ℝ 2 C.g C.U ∧ C.S.DefMatrix C.U C.g := by
  let d := (dim C.m C.k).val
  have hd := (dim C.m C.k).pos
  have hP : ContDiffOn ℝ 3 C.P C.U :=
    ((unpack C.m C.k.val).symm.contDiff.comp_contDiffOn
      (contDiffOn_id.prodMk (C.smoothH.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)))).congr
        C.position.2
  have hpd := (Barrier.NoReturn.position C.toNormal).2
  have hm := RankAux.compose_def hd hpd (F := flatten ∘ C.M) C.flow.definableM C.position.1
  let J : (Point C.m →L[ℝ] Point d) →L[ℝ] Matrix (Fin d) (Fin C.m) ℝ :=
    (toEuclideanLin.trans LinearMap.toContinuousLinearMap).symm.toLinearMap.toContinuousLinearMap
  have hj : ContDiffOn ℝ (2 : ℕ) (jacobian C.P) C.U :=
    J.contDiff.comp_contDiffOn (hP.fderiv_of_isOpen C.base.1 (by norm_num))
  have hM : ContDiffOn ℝ (2 : ℕ) (C.M ∘ C.P) C.U := C.smoothM.of_le (by norm_num)
  have hg := FrameCalc.smooth_mul (FrameCalc.smooth_mul
    (FrameCalc.smooth_transpose (j := 2) hj) hM) hj
  have hgd := RankAux.pullback_def hd C.base.1 hpd (hP.of_le (by norm_num))
    (M := C.M ∘ C.P) hm
  refine ⟨hg.congr (fun _ h ↦ C.metric _ h),?_⟩
  unfold OMinimal.DefMatrix OMinimal.DefMap at hgd ⊢
  convert hgd using 1
  apply Set.image_congr
  intro b hb
  simp only [C.metric b hb,Function.comp_apply]

/-- Lemma 4.7 (lem:sphere-field, it:sphere-data). The block
inclusion with zero in the radial position is linear. -/
def pad (m : ℕ) : Mat m →ₗ[ℝ] Mat (m + 1) where
  toFun A := diskDiag A 0
  map_add' A B := by
    ext i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp [diskDiag]
  map_smul' c A := by
    ext i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp [diskDiag]

/-- Lemma 4.7 (lem:sphere-field, it:sphere-data). Append the
constant unit radial metric without any additional regularity assumption. -/
theorem metric_smooth : ContDiffOn ℝ 2 L.gbar C.polarDomain := by
  have hb : ContDiff ℝ 2 (fstCoord C.m 1) := (unpack _ _).contDiff.fst
  have hg := (base_metric C).1.comp hb.contDiffOn
    (show MapsTo (fstCoord C.m 1) C.polarDomain C.U from fun _ h ↦ h.1)
  refine (((pad C.m).toContinuousLinearMap.contDiff.comp_contDiffOn hg).add
    (contDiffOn_const (c := diskDiag (0 : Mat C.m) (1 : Mat 1)))).congr ?_
  intro y hy
  rw [diagonal_eq C L hy]
  change _ = diskDiag (C.g (fstCoord C.m 1 y)) (0 : Mat 1) + _
  ext i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp [diskDiag]

#print axioms diagonal_eq
#print axioms base_metric
#print axioms pad
#print axioms metric_smooth

end DefinableGradient.Polar.Comparison
