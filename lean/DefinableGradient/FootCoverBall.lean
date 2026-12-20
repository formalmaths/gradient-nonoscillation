module

public import DefinableGradient.FootTransfer

/-! # Banach's theorem on the quarter-width ball -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ψ : Point C.m × Point C.k → Point C.m)

/-- Lemma 3.13 (nri:glorder:dual). Apply the mean
value theorem and then Banach's theorem on the closed quarter-width
ball to solve l(y,v) = u. -/
theorem cover_ball
    {W : Set (Point C.m)} (hw : W ⊆ C.U) (ho : IsOpen W)
    (hc : ContDiffOn ℝ 2 ψ (W ×ˢ enlarged C))
    {Y} (hs : Y ⊆ W)
    (hf : ∀ y ∈ Y, ∀ z ∈ enlarged C,
      ‖phi C ψ (y, z) - y‖ < C.a y / 16 ∧
      ‖fderiv ℝ (fun x ↦ ell C ψ (x, C.a y • z)) y - ContinuousLinearMap.id ℝ _‖ < 1 / 2 ∧
      |1 - C.a y * (C.a (phi C ψ (y, z)))⁻¹| < 1 / 4)
    {u} (hu : u ∈ C.U) (v : Point C.k)
    (ht : ∀ y ∈ Metric.closedBall u (C.a u / 4), y ∈ Y ∧ ‖v‖ < (C.K + 2) * C.a y) :
    ∃ y ∈ Metric.closedBall u (C.a u / 4), ell C ψ (y, v) = u := by
  let B := Metric.closedBall u (C.a u / 4)
  let f := fun y ↦ y - ell C ψ (y,v)
  let T := fun y ↦ u + f y
  have hp := C.width.2.1 _ hu
  have hu' : u ∈ B := Metric.mem_closedBall_self (by positivity)
  have h₀ : ‖f u‖ < C.a u / 16 :=
    (ell_bounds C ψ hw ho hc hs hf (ht _ hu').1 (ht _ hu').2).1
  have hl (y) (hy : y ∈ B) (x) (hx : x ∈ B) : ‖f y - f x‖ ≤ ‖y - x‖ / 2 :=
    half_displacement C ψ hw ho hc hs hf (convex_closedBall _ _) ht hy hx
  have hb (y) (hy : y ∈ B) : ‖f y‖ ≤ C.a u / 16 + ‖y - u‖ / 2 ∧
      C.a u / 16 + ‖y - u‖ / 2 < C.a u / 4 := by
    have h := hl y hy u hu'
    change y ∈ Metric.closedBall u (C.a u / 4) at hy
    rw [Metric.mem_closedBall,dist_eq_norm] at hy
    exact ⟨by linarith [norm_le_norm_sub_add (f y) (f u)],by linarith⟩
  have hm : MapsTo T B B := by
    intro y hy
    change u + f y ∈ Metric.closedBall u (C.a u / 4)
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    exact (hb y hy).1.trans (hb y hy).2.le
  have hcon : ContractingWith (1 / 2) (hm.restrict T B B) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro p q
    change dist (u + f p) (u + f q) ≤ _ * dist p.val q.val
    rw [dist_add_left,dist_eq_norm,dist_eq_norm]
    simpa [div_eq_mul_inv,mul_comm] using hl p p.property q q.property
  obtain ⟨y,hy,hfix,_⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hm hcon hu' (edist_ne_top _ _)
  have he : u + (y - ell C ψ (y,v)) = y := hfix
  rw [← add_sub_assoc,sub_eq_iff_eq_add,add_comm u,add_right_inj] at he
  exact ⟨y,hy,he.symm⟩

#print axioms cover_ball

end DefinableGradient.NormalChart.Foot
