module

public import DefinableGradient.ExceptionalProfileGammaBound
public import Mathlib.Tactic.Module

/-! # The graph error on the selected visits -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ExceptionalProfile
open Matrix OMinimal Formula Minimum Time FrameRows

variable (C : Width) {O : Set (Point C.m)} {K H : ℝ} {A : Mat C.k}
  {R : Matrix (Fin C.k) (Fin C.m) ℝ}
  {b : ℝ → Point C.m} {ζ v : ℝ → Point C.k}
open Visits
open Exceptional Blocks
variable {p e : Point C.k} {𝓐 : Set (Set (Point (dim C.m C.k)))}
  {w : ℕ → Point C.k} {f g : Point C.m → ℝ} {θ : ℝ}
  {Q : ℝ → Point (C.m + 1)}
open ScalarCounts

/-- Lemma 3.35(iii) (nri:r3:good, eq:s3-graph-error). The coordinates
agree exactly with the lifted test at σ, and the distance to the graph
is the width times the length of the orthogonal remainder ψ. -/
theorem graph_error (p : Point C.k)
    (hx : ∀ t ∈ C.J, concatenate (b t) (ζ t) = C.x t)
    (hv : ∀ t ∈ C.J ∩ b ⁻¹' C.U, C.a (b t) • v t = ζ t - C.h (b t))
    (hq : ∀ t ∈ good C b, Q t = concatenate (b t) (singletonCoord ⟪e, ζ t⟫)) :
    ∀ t ∈ good C b, Q t = concatenate (b t) (singletonCoord
      (⟪e,C.h (b t)⟫ + C.a (b t) * (⟪e,p⟫ + ⟪e,v t - p⟫))) ∧
      ‖C.x t - gamma C p e (Q t)‖ = C.a (b t) * ‖Polar.project e (v t - p)‖ := by
  intro t ht
  have hj := C.time.domain C.visits.1 ht.1
  have hz := hv t ⟨hj,ht.2.1⟩
  have hz' : ζ t = C.h (b t) + C.a (b t) • v t := by rw [hz,add_sub_cancel]
  have h₁ : ⟪e, ζ t⟫ = ⟪e,C.h (b t)⟫ + C.a (b t) * (⟪e,p⟫ + ⟪e,v t - p⟫) := by
    rw [hz',inner_add_right,real_inner_smul_right,inner_sub_right,add_sub_cancel]
  refine ⟨by rw [hq t ht,h₁],?_⟩
  let z := ⟪e, ζ t⟫ • e + Polar.project e (C.h (b t) + C.a (b t) • p)
  have he : ζ t - z = C.a (b t) • Polar.project e (v t - p) := by
    unfold z Polar.project
    rw [h₁,inner_add_right,real_inner_smul_right,hz']
    module
  have h₂ : ‖concatenate (b t) (ζ t) - concatenate (b t) z‖ =
      C.a (b t) * ‖Polar.project e (v t - p)‖ := by
    rw [Fourth.cat_sub,sub_self,he,← norm_smul_of_nonneg (C.width.2.1 _ ht.2.1).le]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),Fourth.norm_cat,norm_zero,zero_pow
      (by decide : 2 ≠ 0),zero_add]
  rw [hq t ht,gamma_cat,← hx _ hj]
  exact h₂

#print axioms graph_error

end DefinableGradient.NormalChart.ExceptionalProfile
