module

public import DefinableGradient.VisitTollChain

/-! # The integral inequality on the retained visits -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.Toll
open Matrix OMinimal Formula Minimum Time NormalChart

variable (C : DiskVisits) {p : ℕ+} {R τ : ℝ} {E : Set (Point C.m)}
  {l : Point C.m → Point p} {F : ℝ → ℝ}
  {α : Point p}

/-- Proposition 3.40 (nri:glorder:toll, eq:s3-source-integral). Retain
one set B₃ where the second term of the minimum bounds the increment
and the chain rule rewrites the entire observation speed integral. -/
theorem source_integral
    (hlim : ∀ τ ∈ Ioo (0 : ℝ) 1, ∃ B ∈ C.𝓓, B ∩ C.Ldisk ⊆ C.Ldisk ∩ C.y ⁻¹' E ∧
      ∀ t ∈ B ∩ C.Ldisk, ‖profile C.toWidth t‖ ≤ C.K + 1 ∧
        ‖(l ∘ C.y) t - α‖ + ‖C.z t - profile C.toWidth t‖ ≤ τ)
    (hchain : ∀ t ∈ times C E, deriv (l ∘ C.y) t = fderiv ℝ l (C.y t) (deriv C.y t))
    (hin : ∀ τ : ℝ, 0 < τ → ∃ B ∈ C.𝓓, ∀ s ∈ C.Ldisk ∩ C.y ⁻¹' E, ∀ t ∈ C.Ldisk ∩ C.y ⁻¹' E,
      s ≤ t → Icc s t ⊆ (C.Ldisk ∩ C.y ⁻¹' E) ∩ B →
      F t - F s ≤ min τ (R * (∫ v in s..t, ‖fderiv ℝ l (C.y v) (deriv C.y v)‖) -
        (16 : ℝ)⁻¹ * (∫ v in s..t, ‖deriv C.z v‖))) :
    ∃ B ∈ C.𝓓, B ∩ C.Ldisk ⊆ C.Ldisk ∩ C.y ⁻¹' E ∧
      (∀ t ∈ B ∩ C.Ldisk, ‖profile C.toWidth t‖ ≤ C.K + 1) ∧
      ∀ s ∈ B ∩ C.Ldisk, ∀ t ∈ B ∩ C.Ldisk, s ≤ t → Icc s t ⊆ B ∩ C.Ldisk →
      F t - F s ≤ R * (∫ v in s..t, ‖deriv (l ∘ C.y) v‖) -
        (16 : ℝ)⁻¹ * (∫ v in s..t, ‖deriv C.z v‖) := by
  obtain ⟨X,hX,hL,h⟩ := hlim _ (show (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 by constructor <;> norm_num)
  obtain ⟨Y,hY,hmin⟩ := hin 1 zero_lt_one
  have h₁ : (X ∩ Y) ∩ C.Ldisk ⊆ X ∩ C.Ldisk := fun _ h ↦ ⟨h.1.1,h.2⟩
  have hs := h₁.trans hL
  refine ⟨_,C.time.inter hX hY,hs,fun t ht ↦ (h _ (h₁ ht)).1,?_⟩
  intro s hs' t ht hst hI
  have hsub : Icc s t ⊆ (C.Ldisk ∩ C.y ⁻¹' E) ∩ Y :=
    fun _ hb ↦ ⟨hs (hI hb),(hI hb).1.2⟩
  have he : (∫ v in s..t, ‖deriv (l ∘ C.y) v‖) =
      ∫ v in s..t, ‖fderiv ℝ l (C.y v) (deriv C.y v)‖ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hst]
    intro v hv
    have hle := (hsub hv).1
    have hv' := hle.1
    rw [C.inDisk] at hv'
    exact congrArg norm (hchain v ⟨hv'.1,hle.2⟩)
  rw [he]
  exact (hmin s (hs hs') t (hs ht) hst hsub).trans (min_le_right _ _)

#print axioms source_integral

end DefinableGradient.Visits.Toll
