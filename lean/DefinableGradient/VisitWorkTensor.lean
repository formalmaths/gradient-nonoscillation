module

public import DefinableGradient.VisitWorkFamily
public import DefinableGradient.FrameRegular
public import DefinableGradient.FrameProjected

/-! # The width tensor and positivity of the disk metric -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.DiskWork
open Matrix OMinimal Formula Minimum Time NormalChart

variable (C : DiskVisits) {p : ℕ+} {O U E : Set (Point C.m)}
  {φ : Point C.m → Point p}
open FrameCalc FrameSmooth

/-- Lemma 3.41 (lem:s3-work), smoothness and definability of the added
outer product of the width gradient. -/
theorem tensor_data :
    let T := fun y ↦ vecMulVec (gradient C.a y).ofLp (gradient C.a y).ofLp
    ContDiffOn ℝ 2 T C.U ∧ MDef C.S C.U T := by
  intro T
  have hc := Foot.grad_regular C.toDisk
  have hs : ContDiffOn ℝ 2 (flatten ∘ T) C.U := by
    apply contDiffOn_euclidean.mpr
    intro i
    exact (contDiffOn_euclidean.mp hc (finProdFinEquiv.symm i).1).mul
      (contDiffOn_euclidean.mp hc (finProdFinEquiv.symm i).2)
  refine ⟨((readMatrix C.m C.m).contDiff.comp_contDiffOn hs).congr
    (fun _ _ ↦ (unflat_flatten _).symm),?_⟩
  have hg := gradient_def C.S (n := ⟨C.m,C.positiveDim⟩) C.base.1
    (C.width.1.of_le (by norm_num)) C.width.2.2
  let n := C.m + C.m * C.m
  have hn := Nat.add_pos_left C.positiveDim (C.m * C.m)
  have h : Test C.S (fun t : Point n ↦ ∃ v : Point C.m,
      (fstCoord C.m _ t ∈ C.U ∧ v = gradient C.a (fstCoord C.m _ t)) ∧
      last C.m (C.m * C.m) t = flatten (vecMulVec v.ofLp v.ofLp)) := by
    apply exists_point hn C.positiveDim
    refine (graph hg (Nat.add_pos_left hn _) C.positiveDim
      ((first C.m _).lift C.m) (second _ _)).conj ?_
    exact ((second C.m (C.m * C.m)).lift C.m).eq (fun i ↦
      (second n C.m (finProdFinEquiv.symm i).1).mul
        (second n C.m (finProdFinEquiv.symm i).2)) C.S
  apply map_of_test
  apply iff_test h
  intro t
  constructor
  · rintro ⟨_,⟨hu,rfl⟩,he⟩
    exact ⟨hu,he⟩
  · exact fun hh ↦ ⟨_,⟨hh.1,rfl⟩,hh.2⟩

/-- Lemma 3.41 (lem:s3-work). The graph differential is injective.
Pull back the physical positive definite metric, then add the
positive semidefinite tensor. -/
theorem positive : MetricValues C.U C.G := by
  intro y hy
  have hin : Function.Injective (jacobian C.P y).mulVec := by
    intro x z he
    have h : toEuclideanLin (jacobian C.P y) (WithLp.toLp 2 x) =
        toEuclideanLin (jacobian C.P y) (WithLp.toLp 2 z) := congrArg (WithLp.toLp 2) he
    have hu := congrArg (unpack C.m C.k.val) h
    erw [ExceptionalProfile.tangent C.toWidth hy,ExceptionalProfile.tangent C.toWidth hy,
      unpack_cat,unpack_cat] at hu
    exact WithLp.toLp_injective 2 (congrArg Prod.fst hu)
  have hm := (C.flow.metric _ (C.position.1 hy)).2
  have hg := gram_pos _ _ hm hin
  have ht := Matrix.posSemidef_vecMulVec_self_star (gradient C.a y).ofLp
  rw [star_trivial] at ht
  have hp : (C.G y).PosDef := by
    rw [C.metricG y hy,C.metric y hy]
    exact hg.add_posSemidef ht
  exact ⟨by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hp.isHermitian.eq.symm,hp⟩

#print axioms tensor_data
#print axioms positive

end DefinableGradient.Visits.DiskWork
