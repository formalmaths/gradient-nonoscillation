module

public import DefinableGradient.CoverProjection
public import DefinableGradient.GraphLift
import Mathlib.Tactic.Linarith

/-! # Extending a codimension-one cover over a free real coordinate -/

@[expose] public section
noncomputable section
open Set WithLp
namespace DefinableGradient.Cover
open Formula OMinimal

/-- Lemma 2.37 (pre:cover), separate the square of the last coordinate. -/
theorem last_square {m : ℕ} (z : Point (m + 1)) :
    ‖z‖ ^ 2 = ‖fstCoord m 1 z‖ ^ 2 + z (Fin.last m) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

/-- Lemma 2.37 (pre:cover), extend U by the identity on the free coordinate
and interchange the last two coordinates. The projected squared norm gains
precisely the square of the free coordinate. -/
theorem cylinder_rotation {m : ℕ} (U : Point (m + 1) ≃ₗᵢ[ℝ] Point (m + 1)) :
    ∃ V : Point (m + 1 + 1) ≃ₗᵢ[ℝ] Point (m + 1 + 1), ∀ z,
      ‖fstCoord (m + 1) 1 (V z)‖ ^ 2 =
        ‖fstCoord m 1 (U (fstCoord (m + 1) 1 z))‖ ^ 2 + z (Fin.last (m + 1)) ^ 2 := by
  let σ := Equiv.swap (Fin.last (m + 1)) (Fin.last m).castSucc
  let V := (GraphLift.base_rotation U 1).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm)
  refine ⟨V, fun z ↦ ?_⟩
  have h : V z (Fin.last (m + 1)) = U (fstCoord (m + 1) 1 z) (Fin.last m) := by
    change GraphLift.base_rotation U 1 z (σ (Fin.last (m + 1))) = _
    rw [show σ (Fin.last (m + 1)) = (Fin.last m).castSucc from Equiv.swap_apply_left _ _]
    exact Fin.append_left (U (fstCoord (m + 1) 1 z)).ofLp (last (m + 1) 1 z).ofLp (Fin.last m)
  have hV := last_square (V z)
  have hU := last_square (U (fstCoord (m + 1) 1 z))
  rw [V.norm_map, h] at hV
  rw [U.norm_map] at hU
  linarith only [hV, hU, last_square z]

#print axioms last_square
#print axioms cylinder_rotation

/-- Lemma 2.37 (pre:cover), lift a codimension-one cover to a full cylinder.
Each inverse Lipschitz bound L becomes max L 1. -/
theorem cylinder {S : OMinimal} {m : ℕ} {B : Set (Point (m + 1))}
    (hp : ProjectionPieces S (Nat.lt_succ_self m) B) :
    ProjectionPieces S (Nat.lt_succ_self (m + 1))
      {z : Point (m + 1 + 1) | fstCoord (m + 1) 1 z ∈ B} := by
  obtain ⟨P, hP, hc, hw⟩ := hp
  let π := fstCoord (m + 1) 1
  let cyl := fun W ↦ π ⁻¹' W
  refine ⟨cyl '' P, hP.image cyl, ?_, ?_⟩
  · intro z hz
    obtain ⟨W, hW, hzw⟩ := hc (π z) hz
    exact ⟨cyl W, mem_image_of_mem cyl hW, hzw⟩
  rintro _ ⟨W, hW, rfl⟩
  obtain ⟨hd, U, L, hL, hl⟩ := hw W hW
  obtain ⟨V, hV⟩ := cylinder_rotation U
  let C := max L 1
  have hC : 1 ≤ C := le_max_right _ _
  have hC' : 0 ≤ C := zero_le_one.trans hC
  refine ⟨(first (m + 1) 1).mem (Nat.succ_pos _) (Nat.succ_pos _) hd, V, C, hC', ?_⟩
  intro x hx y hy
  have h : ‖π (x - y)‖ ≤ C * ‖fstCoord m 1 (U (π (x - y)))‖ :=
    (hl (π x) hx (π y) hy).trans (mul_le_mul_of_nonneg_right (le_max_left L 1) (norm_nonneg _))
  change ‖x - y‖ ≤ C * ‖fstCoord (m + 1) 1 (V (x - y))‖
  apply le_of_sq_le_sq _ (mul_nonneg hC' (norm_nonneg _))
  rw [last_square (x - y), mul_pow, hV, mul_add]
  refine add_le_add ?_ (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hC))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

#print axioms cylinder

end DefinableGradient.Cover

