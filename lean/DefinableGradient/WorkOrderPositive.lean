module

public import DefinableGradient.WorkOrderReserve

/-! # Strict positivity and length of the work density -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Reserve) {e : Point C.m × ℝ → ℝ} {σ : Point C.m × ℝ → Point C.k}
  {M : ℝ} {y : Point C.m} {v : ℝ}

/-- Theorem 3.32 (nri:tilted:order, eq:work-kernel). The density
on one band before the primitive is taken. -/
def kernel (e : Point C.m × ℝ → ℝ) (z : Point C.m × ℝ) : ℝ :=
  deriv (fun t ↦ e (z.1, t)) z.2 / (C.a z.1 * C.μ (z.1, e z))

/-- Theorem 3.32 (nri:tilted:order, eq:work-density).
The two expressions for μ agree. In the second the sign disappears. -/
theorem mu_eq {E : ℝ} (h : (y, E) ∈ C.levelsV) :
    C.μ (y, E) = Real.sqrt (‖C.Astar (y, E)‖ ^ 2 + C.a y ^ 2 *
      ‖fderiv ℝ C.j y (toEuclideanLin (C.G y)⁻¹ (C.qstar (y, E)))‖ ^ 2) := by
  obtain ⟨hx,hp,hu⟩ := C.reserve _ h
  rw [hu,hp,hx,map_neg,norm_neg,mul_pow]

/-- Theorem 3.32 (nri:tilted:order, eq:work-positive).
Cauchy–Schwarz, first with the actual speed and then with M. -/
theorem positive (hy : y ∈ C.V) (hle : (y, e (y, v)) ∈ C.levelsV)
    (hc : Chain C.toProfile e σ y v (e (y, v)))
    (hb : ‖deriv (fun t ↦ σ (y, t)) v‖ ≤ M) :
    let E := e (y, v)
    let u := deriv (fun t ↦ e (y, t)) v
    let b := ‖deriv (fun t ↦ σ (y, t)) v‖
    0 < u ∧ u ≤ C.a y * ‖C.Astar (y, E)‖ * b ∧
    u ≤ M * C.a y * ‖C.Astar (y, E)‖ ∧
    M * C.a y * ‖C.Astar (y, E)‖ ≤ M * C.a y * C.μ (y, E) ∧
    ‖C.Astar (y, E)‖ ≤ C.μ (y, E) ∧ 0 < ‖C.Astar (y, E)‖ ∧ 0 < C.μ (y, E) := by
  intro E u b
  have ha := C.width.2.1 y ((C.family.members _ C.mem.1).1 hy)
  have hM := (norm_nonneg _).trans hb
  have hh : ‖C.Astar (y, E)‖ ≤ C.μ (y, E) := by
    rw [mu_eq C hle]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))
  have h₁ : u ≤ C.a y * ‖C.Astar (y, E)‖ * b := by
    rw [mul_assoc]
    exact hc.2.1.le.trans (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) ha.le)
  have h₂ : u ≤ M * C.a y * ‖C.Astar (y, E)‖ :=
    (h₁.trans (mul_le_mul_of_nonneg_left hb (by positivity))).trans_eq (by ring)
  have hp : 0 < ‖C.Astar (y, E)‖ := pos_of_mul_pos_right (hc.1.trans_le h₂) (by positivity)
  exact ⟨hc.1,h₁,h₂,mul_le_mul_of_nonneg_left hh (by positivity),hh,hp,hp.trans_le hh⟩

/-- Theorem 3.32 (nri:tilted:order, eq:work-kernel, eq:work-length
and eq:work-density). Divide only after both factors are positive. -/
theorem kernel_bounds (hy : y ∈ C.V) (hle : (y, e (y, v)) ∈ C.levelsV)
    (hc : Chain C.toProfile e σ y v (e (y, v)))
    (hb : ‖deriv (fun t ↦ σ (y, t)) v‖ ≤ M) :
    let E := e (y, v)
    let u := deriv (fun t ↦ e (y, t)) v
    let f := kernel C e (y, v)
    f ∈ Ioc 0 M ∧ f ≤ ‖deriv (fun t ↦ σ (y, t)) v‖ ∧
    u = C.a y * C.μ (y, E) * f ∧
    u = C.a y * f * Real.sqrt (‖C.Astar (y, E)‖ ^ 2 + C.a y ^ 2 *
      ‖fderiv ℝ C.j y (toEuclideanLin (C.G y)⁻¹ (C.qstar (y, E)))‖ ^ 2) := by
  intro E u f
  have ha := C.width.2.1 y ((C.family.members _ C.mem.1).1 hy)
  obtain ⟨hp,h,_,_,hl,_,hμ⟩ := positive C hy hle hc hb
  have hd : 0 < C.a y * C.μ (y, E) := mul_pos ha hμ
  have hf : f ≤ ‖deriv (fun t ↦ σ (y, t)) v‖ := by
    apply (div_le_iff₀ hd).mpr
    rw [mul_comm _ (C.a y * _)]
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl ha.le) (norm_nonneg _))
  have he : u = C.a y * C.μ (y, E) * f := (mul_div_cancel₀ _ hd.ne').symm
  exact ⟨⟨div_pos hp hd,hf.trans hb⟩,hf,he,he.trans (by rw [mu_eq C hle]; ring)⟩

#print axioms kernel
#print axioms mu_eq
#print axioms positive
#print axioms kernel_bounds

end DefinableGradient.Levels.WorkOrder
