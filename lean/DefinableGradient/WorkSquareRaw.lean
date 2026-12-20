module

public import DefinableGradient.WorkSquareError

/-! # Pointwise field errors and the two observations -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkSquare
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Reserve) {z : Point C.m × Point C.k} {E : ℝ}

/-- Lemma 3.28(i,ii) (lem:work-square, eq:work-raw, eq:work-error),
insert ε = (16B)⁻¹ in all three estimates. -/
theorem raw (hz : z ∈ C.visits C.V) (he : E = C.H z)
    {B : ℝ} (hB : B = 4 * C.L * (1 + C.Λ))
    (hw : max ‖C.Y z + toEuclideanLin (C.G z.1)⁻¹ (C.q z)‖ ‖C.a z.1 • C.Z z + C.A z‖ ≤
      (16 * B)⁻¹ * ‖C.A z‖ + C.L * C.a z.1 * C.p z) :
    7 * C.sq z ^ 2 / 16 - B * C.a z.1 * C.p z * C.sq z ≤ C.Q z ∧
    C.a z.1 * ‖C.Z z‖ ≤ 2 * C.sq z + C.L * C.a z.1 * C.p z ∧
    ‖C.Y z - C.X (z.1, E)‖ ≤ B * (C.sq z + C.a z.1 * C.p z) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := constants C hB
  have h₆ := zero_lt_one.trans_le h₀
  have hs := (C.square _ hz _ he).1
  have hd := (actual C hz he).1
  have ha := C.width.2.1 _ (actual C hz he).2.2.1
  have ht : 0 ≤ C.a z.1 * C.p z := by rw [C.speed _ hd]; positivity
  obtain ⟨hq,hv,hy⟩ := residuals C hz he (by positivity) hw
  refine ⟨le_trans ?_ hq,le_trans hv ?_,le_trans hy ?_⟩
  · have hu := mul_le_mul_of_nonneg_right h₁ (mul_nonneg ht hs)
    have hl := mul_le_mul_of_nonneg_right h₅ (sq_nonneg (C.sq z))
    linarith only [hu,hl]
  · linarith only [mul_le_mul_of_nonneg_right h₄ hs]
  · linarith only [mul_le_mul_of_nonneg_right h₄ hs,
      mul_le_mul_of_nonneg_right h₂ hs,mul_le_mul_of_nonneg_right h₃ ht]

/-- Lemma 3.28 (lem:work-square, it:work-source), compare the two
observations by the reverse triangle inequality and the operator norm. -/
theorem compare_rows (hz : z ∈ C.visits C.V) (he : E = C.H z)
    {B δ : ℝ} (hδ : 0 < δ) (hc : B * C.a z.1 * ‖fderiv ℝ C.j z.1‖ ≤ δ)
    (hY : ‖C.Y z - C.X (z.1, E)‖ ≤ B * (C.sq z + C.a z.1 * C.p z)) :
    let t := C.a z.1 * C.p z
    let v := C.a z.1 * ‖fderiv ℝ C.j z.1 (C.Y z)‖
    let w := C.a z.1 * C.P (z.1, E)
    t ≤ v ∧ |v - w| ≤ δ * (C.sq z + v) := by
  obtain ⟨hd,hv,hy,_,hr,_⟩ := actual C hz he
  have ha := C.width.2.1 _ hy
  have hs := (C.square _ hz _ he).1
  have ht : 0 ≤ C.a z.1 * C.p z := by rw [C.speed _ hd]; positivity
  have ht' : C.a z.1 * C.p z ≤ C.a z.1 * ‖fderiv ℝ C.j z.1 (C.Y z)‖ := by
    rw [C.speed _ hd]
    exact mul_le_mul_of_nonneg_left (C.rows.2.2.2 z.1 hv _) ha.le
  dsimp only
  refine ⟨ht',?_⟩
  rw [(C.reserve _ hr).2.1,← mul_sub,abs_mul,abs_of_pos ha]
  let D := fderiv ℝ C.j z.1
  have h := abs_norm_sub_norm_le (D (C.Y z)) (D (C.X (z.1,E)))
  rw [← map_sub] at h
  have hv' := h.trans ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_left hY (norm_nonneg D)))
  apply (mul_le_mul_of_nonneg_left hv' ha.le).trans
  calc
    _ = B * C.a z.1 * ‖D‖ * (C.sq z + C.a z.1 * C.p z) := by ring
    _ ≤ δ * (C.sq z + C.a z.1 * C.p z) :=
      mul_le_mul_of_nonneg_right hc (add_nonneg hs ht)
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl ht') hδ.le

#print axioms raw
#print axioms compare_rows

end DefinableGradient.Levels.WorkSquare
