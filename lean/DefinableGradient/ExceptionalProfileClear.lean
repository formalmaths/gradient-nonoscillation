module

public import DefinableGradient.ExceptionalProfileDistance

/-! # Vanishing and clearance of the graph error -/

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

/-- Lemma 3.35(iii) (nri:r3:good, eq:s3-distance, eq:s3-error-bound).
Take aperture one half for convergence and then an aperture with
2θ strictly below εκ for the prescribed wall. -/
theorem cleared (hf : IsTimeFilter C.J (refinement C K b v p e))
    (hd : C.𝓓 ⊆ refinement C K b v p e)
    (hdist : ∀ W : Set (Point (C.m + 1)), IsWall C.S W →
      ∃ Z ∈ refinement C K b v p e, ∃ κ ∈ Ioo (0 : ℝ) 1, Z ⊆ good C b ∧
        ∀ t ∈ Z, 0 < κ * C.a (C.B t) * ⟪e,v t - p⟫ ∧
          κ * C.a (C.B t) * ⟪e,v t - p⟫ ≤ Metric.infDist (Q t) W)
    (hbound : ∀ θ ∈ Ioo (0 : ℝ) 1, ∃ D ∈ refinement C K b v p e, D ⊆ good C b ∧
      ∀ t ∈ D, ‖C.x t - gamma C p e (Q t)‖ ≤ 2 * θ * C.a (C.B t) * ⟪e,v t - p⟫ ∧
        2 * θ * C.a (C.B t) * ⟪e,v t - p⟫ ≤ 2 * θ * C.a (C.B t)) :
    HasLimit (refinement C K b v p e) C.J (fun t ↦ ‖C.x t - gamma C p e (Q t)‖) 0 ∧
    Clearance C.S (refinement C K b v p e) C.J Q (fun t ↦ ‖C.x t - gamma C p e (Q t)‖) := by
  constructor
  · intro ε hε
    obtain ⟨D,hD,_,h⟩ := hbound _ (show (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 by
      constructor <;> norm_num)
    refine hf.upward (hf.inter hD (hd (C.small _ hε))) ?_ (fun _ ht ↦ ht.1)
    rintro t ⟨ht,_,hs⟩
    rw [Function.comp_apply,sub_zero,Real.norm_eq_abs] at hs
    have hh := (h t ht).1.trans (h t ht).2
    norm_num at hh
    exact ⟨hf.domain hD ht,by
      rw [sub_zero,norm_norm]
      exact hh.trans_lt ((le_abs_self _).trans_lt hs)⟩
  · intro W hW ε hε
    obtain ⟨Z,hZ,κ,hκ,_,hz⟩ := hdist _ hW
    let θ := min (1/2) (ε * κ / 4)
    have hθ : θ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_min (by norm_num) (div_pos (mul_pos hε hκ.1) (by norm_num)),
        (min_le_left _ _).trans_lt (by norm_num)⟩
    obtain ⟨D,hD,_,h⟩ := hbound _ hθ
    refine hf.upward (hf.inter hZ hD) ?_ (fun _ ht ↦ ht.1)
    rintro t ⟨ht,ht'⟩
    obtain ⟨hpos,hwall⟩ := hz t ht
    have hm : 0 < C.a (C.B t) * ⟪e,v t - p⟫ := by
      rw [mul_assoc] at hpos
      exact pos_of_mul_pos_right hpos hκ.1.le
    have hl : 2 * θ < ε * κ := by
      linarith [min_le_right (1/2 : ℝ) (ε * κ / 4),mul_pos hε hκ.1]
    refine ⟨hf.domain hZ ht,((h t ht').1.trans_lt ?_).trans_le
      (mul_le_mul_of_nonneg_left hwall hε.le)⟩
    calc
      _ = 2 * θ * (C.a (C.B t) * ⟪e,v t - p⟫) := by ring
      _ < ε * κ * (C.a (C.B t) * ⟪e,v t - p⟫) := mul_lt_mul_of_pos_right hl hm
      _ = _ := by ring

#print axioms cleared

end DefinableGradient.NormalChart.ExceptionalProfile
