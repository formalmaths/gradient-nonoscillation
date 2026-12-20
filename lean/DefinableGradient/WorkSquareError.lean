module

public import DefinableGradient.WorkSquareSpectral

/-! # Cauchy–Schwarz and the two velocity bounds -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkSquare
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Reserve) {z : Point C.m × Point C.k} {E : ℝ}

/-- Lemma 3.28 (lem:work-square, eq:work-error), basic comparisons
for the constants in the field inequalities. -/
theorem constants {B : ℝ} (hB : B = 4 * C.L * (1 + C.Λ)) :
    1 ≤ B ∧ (1 + Real.sqrt C.Λ) * C.L ≤ B ∧ 1 + Real.sqrt C.Λ ≤ B ∧ C.L ≤ B ∧
    (16 * B)⁻¹ ≤ 1 ∧ (1 + Real.sqrt C.Λ) * (16 * B)⁻¹ ≤ 1 / 16 := by
  have hL := C.constant
  have hΛ := C.bound
  have h : Real.sqrt C.Λ ≤ C.Λ := by
    nlinarith [Real.sq_sqrt (show 0 ≤ C.Λ by linarith)]
  have hp := Real.sqrt_nonneg C.Λ
  have h₁ : (1 + Real.sqrt C.Λ) * C.L ≤ B := by
    rw [hB]
    nlinarith
  have h₂ : 1 + Real.sqrt C.Λ ≤ B :=
    (le_mul_of_one_le_right (by positivity) hL).trans h₁
  have h₃ : 1 ≤ B := by linarith
  have h₄ := zero_lt_one.trans_le h₃
  refine ⟨h₃,h₁,h₂,(le_mul_of_one_le_left (zero_le_one.trans hL) (by linarith)).trans h₁,
    inv_le_one_of_one_le₀ (by linarith),?_⟩
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith

/-- Lemma 3.28 (lem:work-square, eq:work-error), Cauchy–Schwarz on
the two residuals and the triangle inequalities for Z and Y − X. -/
theorem residuals (hz : z ∈ C.visits C.V) (he : E = C.H z)
    {ε : ℝ} (hp : 0 < ε)
    (hw : max ‖C.Y z + toEuclideanLin (C.G z.1)⁻¹ (C.q z)‖ ‖C.a z.1 • C.Z z + C.A z‖ ≤
      ε * ‖C.A z‖ + C.L * C.a z.1 * C.p z) :
    let s := C.sq z
    let t := C.a z.1 * C.p z
    s^2 / 2 - (1 + Real.sqrt C.Λ) * s * (ε * s + C.L * t) ≤ C.Q z ∧
    C.a z.1 * ‖C.Z z‖ ≤ s + (ε * s + C.L * t) ∧
    ‖C.Y z - C.X (z.1, E)‖ ≤ ε * s + C.L * t + Real.sqrt C.Λ * s := by
  obtain ⟨hs,hb,_,hQ⟩ := C.square _ hz _ he
  obtain ⟨hd,_,hy,_,hr,_⟩ := actual C hz he
  have ha := C.width.2.1 _ hy
  obtain ⟨hu,hm,hA,_⟩ := bounds C hz he
  let e := ε * C.sq z + C.L * (C.a z.1 * C.p z)
  have h := hw.trans (show ε * ‖C.A z‖ + C.L * C.a z.1 * C.p z ≤ e from
    add_le_add (mul_le_mul_of_nonneg_left hA hp.le) (mul_assoc _ _ _).le)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  have hY := (le_abs_self _).trans ((abs_real_inner_le_norm (C.b z) _).trans
    (mul_le_mul hu h₁ (norm_nonneg _) (by positivity)))
  have hZ := (le_abs_self _).trans ((abs_real_inner_le_norm (C.A z) _).trans
    (mul_le_mul hA h₂ (norm_nonneg _) hs))
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [inner_add_right] at hY
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at hZ
    rw [hQ]
    unfold e at hY hZ
    linarith only [hY,hZ,(polarization C hz he).2]
  · have h' := norm_sub_le (C.a z.1 • C.Z z + C.A z) (C.A z)
    rw [add_sub_cancel_right,norm_smul,Real.norm_of_nonneg ha.le] at h'
    rw [add_comm (C.sq z)]
    exact h'.trans (add_le_add h₂ hA)
  · have h' := norm_sub_le (C.Y z + toEuclideanLin (C.G z.1)⁻¹ (C.q z))
      (toEuclideanLin (C.G z.1)⁻¹ (C.b z))
    have heq : C.Y z - C.X (z.1,E) = (C.Y z + toEuclideanLin (C.G z.1)⁻¹ (C.q z)) -
        toEuclideanLin (C.G z.1)⁻¹ (C.b z) := by
      rw [(C.reserve _ hr).1,hb,map_sub]
      abel
    rw [heq]
    exact h'.trans (add_le_add h₁ hm)

#print axioms constants
#print axioms residuals

end DefinableGradient.Levels.WorkSquare
