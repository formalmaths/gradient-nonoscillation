module

public import DefinableGradient.LiftRowsEquation
public import DefinableGradient.RowsChoice

/-! # Definable sample graphs for the determinant selection -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Sample
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace
variable (C : DataLift) {b c : Point C.m} {y z v : Point (C.m + 1)}
    {Y : Mat (C.m + 1)} {i : Fin C.q}
open FrameCalc Rows
variable {k : ℕ} {x : Point k → Point C.m} {w r : Point k → Point (C.m + 1)}
    {M N : Point k → Mat (C.m + 1)}

/-- Lemma 4.11 (nri:pk:lift, eq:lift-select). The graph of each
weighted row uses the actual gradient on the open observation domain. -/
theorem weighted_test (hk : 0 < k) (hx : Tuple x) (hw : Tuple w) (hr : Tuple r) (i : Fin C.q) :
    Test C.S (fun y ↦ x y ∈ C.U ∧ w y ∈ C.O ∧ r y = weighted C (x y) i (w y)) := by
  let p := C.m + 1
  let g := gradient (fun z ↦ C.f z i)
  have hp := Nat.succ_pos C.m
  have hd := gradient_def C.S (n := ⟨p,hp⟩) C.obsDomain.2.2.1
    (contDiffOn_euclidean.mp C.obs.1 i) (RankAux.coord_def hp C.q.pos C.obs.2.2 i)
  have h : Test C.S (fun y ↦ ∃ t : ℝ, (x y ∈ C.U ∧ t = C.a (x y)) ∧
      ∃ G : Point p, (w y ∈ C.O ∧ G = g (w y)) ∧
      ∃ u n : ℝ, t * u = 1 ∧ 0 ≤ n ∧ n^2 = ‖G‖^2 ∧
        ∀ j, (1 + ‖u • (w y - horizontal (x y))‖^2)^2 * (1 + t * n) * r y j =
          ⟪G,direction (w y) (EuclideanSpace.basisFun (Fin p) ℝ j)⟫) := by
    apply exists_real hk
    refine Test.conj (scalar C.width.2.2 (Nat.succ_pos _) C.positiveDim
      (hx.lift _) (second _ _ 0)) ?_
    apply exists_point (Nat.succ_pos _) hp
    have hd' := Nat.add_pos_left (Nat.succ_pos k) p
    exact (graph hd hd' hp ((hw.lift 1).lift _) (second _ _)).conj
      (equations_test C hd' ((hx.lift 1).lift _) ((hw.lift 1).lift _) (second _ _)
        ((hr.lift 1).lift _) ((second _ 1 0).lift _))
  apply iff_test h
  intro y
  constructor
  · rintro ⟨_,⟨hu,rfl⟩,_,⟨hz,rfl⟩,u,n,he,hn,hs,hj⟩
    have hu' : u = (C.a (x y))⁻¹ := eq_inv_of_mul_eq_one_right he
    have hn' : n = ‖g (w y)‖ := (sq_eq_sq₀ hn (norm_nonneg _)).mp hs
    subst u n
    exact ⟨hu,hz,(weighted_iff C hu _ _ i).mpr hj⟩
  rintro ⟨hu,hz,he⟩
  exact ⟨_,⟨hu,rfl⟩,_,⟨hz,rfl⟩,_,_,mul_inv_cancel₀ (C.width.2.1 _ hu).ne',
    norm_nonneg _,rfl,(weighted_iff C hu _ _ i).mp he⟩

/-- Lemma 4.11 (nri:pk:lift, eq:lift-select). Quantify over all
matrices of sample rows, allowing different indices and points by row. -/
theorem matrices_test (hk : 0 < k) (hx : Tuple x) (hm : Terms M) :
    Test C.S (fun y ↦ x y ∈ C.U ∧ M y ∈ matrices C (x y)) := by
  have h : Test C.S (fun y ↦ ∀ j, ∃ i, ∃ z, x y ∈ C.U ∧ z ∈ C.O ∧
      toLp 2 (M y j) = weighted C (x y) i z) := by
    refine Test.all _ fun j ↦ Test.ex _ fun i ↦ ?_
    apply exists_point hk (Nat.succ_pos C.m)
    have hr : Tuple (fun y ↦ (toLp 2 (M y j) : Point (C.m + 1))) := hm j
    exact weighted_test C (Nat.add_pos_left hk _) (hx.lift _) (second _ _) (hr.lift _) i
  apply iff_test ((hx.mem hk C.positiveDim C.base.2).conj h)
  intro y
  apply and_congr_right
  intro hu
  exact ⟨fun h j ↦ let ⟨i,z,_,hz,he⟩ := h j; ⟨i,z,hz,he⟩,
    fun h j ↦ let ⟨i,z,hz,he⟩ := h j; ⟨i,z,hu,hz,he⟩⟩

#print axioms weighted_test
#print axioms matrices_test

end DefinableGradient.Lift.Sample
