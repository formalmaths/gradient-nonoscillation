module

public import DefinableGradient.VisitWorkTensor

/-! # The base metric on the common domain -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.DiskWork
open Matrix OMinimal Formula Minimum Time NormalChart

variable (C : DiskVisits) {p : ℕ+} {O U E : Set (Point C.m)}
  {φ : Point C.m → Point p}
open FrameCalc

/-- Lemma 3.41 (lem:s3-work), regularity and definability of G on the
original base. Use the expression DPᵀ M DP plus the width tensor. -/
theorem metric_data : ContDiffOn ℝ 2 C.G C.U ∧ C.S.DefMatrix C.U C.G := by
  let D := jacobian C.P
  let M := C.M ∘ C.P
  let T := fun y ↦ vecMulVec (gradient C.a y).ofLp (gradient C.a y).ofLp
  let G := fun y ↦ (D y)ᵀ * M y * D y + T y
  have he : EqOn C.G G C.U := by
    intro y hy
    rw [C.metricG y hy,C.metric y hy]
    rfl
  have hD : ContDiffOn ℝ 2 D C.U := (Foot.graph_regular C.toDisk).2
  obtain ⟨hT,hTd⟩ := tensor_data C
  have hc : ContDiffOn ℝ 2 G C.U :=
    (smooth_mul (j := 2) (smooth_mul (j := 2) (smooth_transpose (j := 2) hD) C.smoothM)
      hD).add hT
  refine ⟨hc.congr he,?_⟩
  have hm := C.positiveDim
  have hd := (dim C.m C.k).pos
  have hp := (Barrier.NoReturn.position C.toNormal).2
  have hM : MDef C.S C.U M :=
    RankAux.compose_def hd hp C.flow.definableM C.position.1
  have hJ : MDef C.S C.U D :=
    RankAux.jacobian_def hd C.base.1 hp ((Foot.graph_regular C.toDisk).1.of_le (by norm_num))
  have hbase := ((hJ.tr hm hd hm).mul hM hm hm hd hd).mul hJ hm hm hd hm
  have hg : MDef C.S C.U G :=
    hbase.combine hTd hm (Nat.mul_pos hm hm) (Nat.mul_pos hm hm) (fun A B ↦ A + B)
      (fun hx hy i j ↦ (hx i j).add (hy i j))
  change C.S.DefMap C.U (flatten ∘ C.G)
  change C.S.DefMap C.U (flatten ∘ G) at hg
  unfold OMinimal.DefMap at hg ⊢
  simp only [Function.comp_apply] at hg ⊢
  rwa [image_congr (fun y hy ↦ congrArg (concatenate y) (congrArg flatten (he hy)))]

/-- Lemma 3.41 (lem:s3-work), retain one uniform bound for G and its
inverse on the intersection with the observation domain. -/
theorem metric (hU : U ∈ C.family) (hs : U ⊆ C.W) :
    ContDiffOn ℝ 2 C.G U ∧ C.S.DefMatrix U C.G ∧ MetricValues U C.G ∧
    ∃ L : ℝ, 1 ≤ L ∧ ∀ y ∈ U, ‖C.G y‖ + ‖(C.G y)⁻¹‖ ≤ L := by
  obtain ⟨hc,hd⟩ := metric_data C
  obtain ⟨L,hL⟩ := C.bounded
  have hm := C.positiveDim
  exact ⟨hc.mono hU.1,C.S.defMap_subset hm (Nat.mul_pos hm hm) hd hU.2.1 hU.1,
    fun y hy ↦ positive C y (hU.1 hy),max 1 L,le_max_left _ _,
    fun _ hy ↦ (hL (mem_image_of_mem _ (hs hy))).trans (le_max_right _ _)⟩

#print axioms metric_data
#print axioms metric

end DefinableGradient.Visits.DiskWork
