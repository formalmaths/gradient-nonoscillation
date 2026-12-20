module

public import DefinableGradient.AnnulusInput

/-! # The derivative and normal frame in the observation list -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Annulus
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) {q : ℕ+} {j : Point (C.m + 1) → Point q}
    {D G : Set ℝ} {O E Z : Set (Point (C.m + 1))}
    {A W : Set (Point C.m)} {a : Point C.m → ℝ}

open FrameCalc FrameSmooth

/-- Lemma 4.9 (lem:annulus-transfer, eq:annulus-input). Bound the
matrix of d columns using the chart estimate and the contractions
of the two coordinate projections. -/
theorem frame_bound (b) (hb : b ∈ C.U) : ‖frame C b‖ ≤ C.H := by
  have hδ := (C.distance b hb).1.1
  have he : 0 ≤ C.δ b * (‖iteratedFDeriv ℝ 2 C.P b‖ + ‖fderiv ℝ C.N b‖) := by positivity
  have h : ‖jacobian C.P b‖ + ‖C.N b‖ ≤ C.H := by
    rw [jac_norm]
    linarith [C.chartBound b hb,norm_nonneg (C.g b),norm_nonneg (C.g b)⁻¹]
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans C.bounds.1)
  intro x
  obtain ⟨⟨u,v⟩,rfl⟩ := (unpack C.m C.k.val).symm.surjective x
  change ‖toEuclideanLin (columns (jacobian C.P b) (C.N b)) (concatenate u v)‖ ≤
    C.H * ‖concatenate u v‖
  rw [columns_action]
  refine (norm_add_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
  rw [add_mul]
  exact add_le_add ((l2_opNorm_mulVec (jacobian C.P b) u.ofLp).trans
    (mul_le_mul_of_nonneg_left (Fourth.norm_first _ _) (norm_nonneg _)))
    ((l2_opNorm_mulVec (C.N b) v.ofLp).trans
      (mul_le_mul_of_nonneg_left (chart_second_bound _ _) (norm_nonneg _)))

/-- Lemma 4.9 (lem:annulus-transfer, eq:annulus-input). Regularity and
definability of the flattened columns (DP,N) pulled back by the base. -/
theorem frame_data {V : Set (Point (C.m + 1))} (hd : C.S.DefSet V)
    (hs : V ⊆ C.polarDomain) :
    let f := fun y : Point (C.m + 1) ↦ flatten (frame C (base y))
    Bornology.IsBounded (f '' V) ∧ C.S.DefMap V f ∧ ContDiffOn ℝ 1 f V := by
  have hm := (access C).2
  have hk := C.k.pos
  have hn := (dim C.m C.k).pos
  have hP := Barrier.NoReturn.position C.toNormal
  have hj : MDef C.S C.U (jacobian C.P) :=
    RankAux.jacobian_def hn C.base.1 hP.2 (hP.1.of_le (by norm_num))
  have hN : MDef C.S C.U C.N := C.frame.2
  have hf : MDef C.S C.U (frame C) := by
    apply hj.combine hN hm (Nat.mul_pos hn hm) (Nat.mul_pos hn hk) (fun A N ↦ columns A N)
    intro n X Y hx hy i j
    cases j using Fin.addCases with
    | left l => simpa only [columns,Fin.append_left] using hx i l
    | right l => simpa only [columns,Fin.append_right] using hy i l
  have hbase : C.S.DefMap V (Lift.base (m := C.m)) := by
    apply map_of_test
    exact ((first _ _).mem (Nat.add_pos_left (Nat.succ_pos _) _) (Nat.succ_pos _) hd).conj
      ((second _ _).eq ((first C.m 1).lift C.m) C.S)
  have hb : MapsTo Lift.base V C.U := fun _ h ↦ (hs h).1
  have hc : ContDiffOn ℝ 1 (frame C) C.U :=
    RankAux.regular_columns (p := 1) C.base.1 hP.1 C.frame.1
  have h' : ContDiffOn ℝ 1 (Lift.base (m := C.m)) V :=
    (unpack C.m 1).contDiff.fst.contDiffOn
  exact ⟨pack_bounded (N := frame C ∘ Lift.base) (fun y h ↦ frame_bound C _ (hb h)),
    RankAux.compose_def hm hbase hf hb,(pack _ _).contDiff.comp_contDiffOn (hc.comp h' hb)⟩

#print axioms frame_bound
#print axioms frame_data

end DefinableGradient.Lift.Annulus
