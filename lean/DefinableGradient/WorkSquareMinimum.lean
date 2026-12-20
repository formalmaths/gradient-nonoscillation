module

public import DefinableGradient.WorkSquareCut

/-! # Selection and polarization of the work square -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkSquare
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Reserve) {z : Point C.m × Point C.k} {E : ℝ}

/-- Lemma 3.28 (lem:work-square, eq:profile-min), the first coordinate
of the lexicographic comparison and the two cost evaluations. -/
theorem minimum (hz : z ∈ C.visits C.V) (he : E = C.H z) :
    C.F z.1 (C.f (z.1, E)) ≤ C.F z.1 (C.data z) ∧
    C.F z.1 (C.f (z.1, E)) =
      ⟪C.qstar (z.1, E),toEuclideanLin (C.G z.1)⁻¹ (C.qstar (z.1, E))⟫ +
        ‖C.Astar (z.1, E)‖^2 ∧
    C.F z.1 (C.data z) = ⟪C.q z,toEuclideanLin (C.G z.1)⁻¹ (C.q z)⟫ + ‖C.A z‖^2 ∧
    ⟪C.qstar (z.1, E),toEuclideanLin (C.G z.1)⁻¹ (C.qstar (z.1, E))⟫ +
      ‖C.Astar (z.1, E)‖^2 ≤ ⟪C.q z,toEuclideanLin (C.G z.1)⁻¹ (C.q z)⟫ + ‖C.A z‖^2 := by
  obtain ⟨hd,_,hy,hE,_,hp⟩ := actual C hz he
  have hmin := C.definitions.2.2.2.2
  have hh := (Choice.lex_iff _ _ _ _).mp (hmin.2.2 _ hE _ hp).2
  have hl : C.F z.1 (C.f (z.1,E)) ≤ C.F z.1 (C.data z) :=
    hh.elim le_of_lt fun h ↦ h.1.le
  have h₁ := C.cost z.1 hy _ (hmin.2.1 _ hE)
  have h₂ := C.cost z.1 hy _ ((Choice.fixed_properties C.toLevel hE).2.1 _ hp)
  rw [C.selected _ hE] at h₁
  rw [C.triple _ hd] at h₂
  refine ⟨hl,?_,?_,?_⟩
  · rw [C.selected _ hE]
    exact h₁
  · rw [C.triple _ hd]
    exact h₂
  · rw [C.selected _ hE,C.triple _ hd,h₁,h₂] at hl
    exact hl

/-- Lemma 3.28 (lem:work-square, eq:work-polarization), retain the
exact cost difference before dropping its nonnegative contribution. -/
theorem polarization (hz : z ∈ C.visits C.V) (he : E = C.H z) :
    2 * ⟪C.b z,toEuclideanLin (C.G z.1)⁻¹ (C.q z)⟫ + 2 * ‖C.A z‖^2 =
      C.sq z ^ 2 + C.F z.1 (C.data z) - C.F z.1 (C.f (z.1, E)) ∧
    C.sq z ^ 2 ≤ 2 * ⟪C.b z,toEuclideanLin (C.G z.1)⁻¹ (C.q z)⟫ + 2 * ‖C.A z‖^2 := by
  obtain ⟨h,h₁,h₂,_⟩ := minimum C hz he
  obtain ⟨_,hb,hs,_⟩ := C.square z hz E he
  have ht := (C.metric.2.2.1 _ (actual C hz he).2.2.1).1
  have hx := DiskMetric.pair_transpose (C.G z.1)⁻¹ (C.q z) (C.qstar (z.1,E))
  rw [Matrix.transpose_nonsing_inv,← ht,real_inner_comm (C.qstar (z.1,E))] at hx
  suffices heq : 2 * ⟪C.b z,toEuclideanLin (C.G z.1)⁻¹ (C.q z)⟫ + 2 * ‖C.A z‖^2 =
      C.sq z ^ 2 + C.F z.1 (C.data z) - C.F z.1 (C.f (z.1,E)) from
    ⟨heq,by linarith only [heq,h]⟩
  rw [hs,h₁,h₂,hb,map_sub,inner_sub_right,inner_sub_left,inner_sub_left,hx]
  ring

#print axioms minimum
#print axioms polarization

end DefinableGradient.Levels.WorkSquare
