module

public import DefinableGradient.StrictBarrierLimit

/-! # The source and cost bounds for strict contacts -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.StrictBarrier
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Reserve) {M θ : ℝ} {e f : Point C.m × ℝ → ℝ}
  {σ : Point C.m × ℝ → Point C.k} {z : Point C.m × Point C.k} {v : ℝ}

/-- Theorem 3.30 (nri:tilted:strict, eq:strict-source), the positive
energy derivative and the normalization control μ on a matching level. -/
theorem source (hz : z ∈ C.visits C.V) (he : C.H z = e (z.1, v))
    (hθ : 0 < θ) (hM : 1 ≤ M) (hf : θ ≤ f (z.1, v))
    (hd : deriv (fun t ↦ e (z.1, t)) v = C.a z.1 * C.μ (z.1, e (z.1, v)) * f (z.1, v))
    (hσ : ‖deriv (fun t ↦ σ (z.1, t)) v‖ ≤ M)
    (hc : Chain C.toProfile e σ z.1 v (e (z.1, v))) :
    let E := e (z.1, v)
    0 < ‖C.Astar (z.1, E)‖ ∧ ‖C.Astar (z.1, E)‖ ≤ C.sq z ∧
      C.a z.1 * C.P (z.1, E) ≤ C.μ (z.1, E) ∧
        C.μ (z.1, E) ≤ M / θ * ‖C.Astar (z.1, E)‖ := by
  intro E
  have ha := C.width.2.1 _ (WorkSquare.actual C hz he.symm).2.2.1
  obtain ⟨h0,hp,_⟩ := WorkSquare.denominator C hz he.symm
  let A := C.Astar (z.1, E)
  let w := deriv (fun t ↦ σ (z.1, t)) v
  have hh : 0 < ⟪A,w⟫ := pos_of_mul_pos_right (hc.1.trans_eq hc.2.1) ha.le
  have hle : ⟪A,w⟫ ≤ ‖A‖ * M :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hσ (norm_nonneg _)))
  have hA : 0 < ‖A‖ := pos_of_mul_pos_left (hh.trans_le hle) (zero_le_one.trans hM)
  refine ⟨hA,(WorkSquare.bounds C hz he.symm).2.2.2,hp,?_⟩
  have hi : C.μ (z.1, E) * f (z.1, v) = ⟪A,w⟫ := by
    apply mul_left_cancel₀ ha.ne'
    rw [← mul_assoc]
    exact hd.symm.trans hc.2.1
  have hmu := (mul_le_mul_of_nonneg_left hf (h0.trans hp)).trans (hi.trans_le hle)
  rw [div_mul_eq_mul_div,le_div_iff₀ hθ,mul_comm M]
  exact hmu

/-- Theorem 3.30 (nri:tilted:strict, eq:strict-cost), the specified
ε absorbs the cost of the two small derivatives. -/
theorem cost {s a p r P u Q B ε : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M) (hθ : 0 < θ) (hr : 0 ≤ r)
    (hε : ε = (16 * B * (1 + 2 * M / θ))⁻¹)
    (hsmall : p + r ≤ ε * u) (hP : a * P ≤ M / θ * s)
    (hu : a * u ≤ 2 * a * P + s) (hq : 7 * s ^ 2 / 16 - B * a * p * s ≤ Q) :
    B * a * (p + r) ≤ s / 16 ∧ 3 * s ^ 2 / 8 ≤ Q := by
  have hb := zero_lt_one.trans_le hB
  have hm := zero_lt_one.trans_le hM
  have he : 0 < ε := by rw [hε]; positivity
  have h1 : a * u ≤ (1 + 2 * M / θ) * s := by
    rw [mul_div_assoc]
    linarith
  have heq : B * (1 + 2 * M / θ) * ε = 1 / 16 := by
    have hpos : 0 < 1 + 2 * M / θ := by positivity
    rw [hε]
    field_simp
  have hle : B * a * (p + r) ≤ s / 16 := by
    calc
      _ ≤ B * a * (ε * u) := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = B * ε * (a * u) := by ring
      _ ≤ B * ε * ((1 + 2 * M / θ) * s) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = B * (1 + 2 * M / θ) * ε * s := by ring
      _ = _ := by rw [heq]; ring
  have hp := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (a := p) hr)
    (show 0 ≤ B * a by positivity)).trans hle
  exact ⟨hle,by linarith [mul_le_mul_of_nonneg_right hp hs.le]⟩

#print axioms source
#print axioms cost

end DefinableGradient.Levels.StrictBarrier
