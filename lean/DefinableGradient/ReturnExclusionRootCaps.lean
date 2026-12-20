module

public import DefinableGradient.ReturnExclusionRootSurvival
public import DefinableGradient.ReturnExclusionFieldConstantsRadius
public import DefinableGradient.PolarItineraryShort
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), cap tests on the time filter -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data)

open Bands
variable (D : CapData) {U₀ U₁ G : Set ℝ} {u : ℝ → ℝ}
    {c : ℝ → Point D.C.m} {E₁ E₂ : Point D.C.m → ℝ}
    {S : Set (Point D.C.k × ℝ)} {ρ : ℝ}

/-- Proposition 6.8 (prop:return), eq:return-cap-times. A member
of the time filter admits a qualified excursion entirely inside
the small-variation set and the selected cap. -/
def capTimes (U₀ G : Set ℝ) (u : ℝ → ℝ) (c : ℝ → Point D.C.m)
    (E₁ E₂ : Point D.C.m → ℝ) (ν : Point D.C.k × ℝ) : Set (Set ℝ) :=
  {T ∈ D.C.𝓓 | ∃ t ∈ qualified D.C G u c E₁ E₂,
    Icc t.1 t.2.2.2 ⊆ T ∩ U₀ ∩ D.C.ω ⁻¹' D.capAt ν}

#print axioms capTimes

/-- Proposition 6.8 (prop:return), after eq:return-cap-times. The
entire interval of every qualified excursion lies in the small-variation
test, by the lower cutoff 1/8 and the positive width. -/
theorem qualified_interval {a : Point D.C.m → ℝ} (ha : a ∈ D.C.accessed)
    (hs : G ⊆ U₁) (hj : U₁ ⊆ D.C.𝓙) (ht : U₁ ∩ D.C.cut a (1 / 8) ⊆ U₀)
    (hu : ∀ t ∈ G, u t = (a (D.C.B t))⁻¹ * D.C.ρ t)
    {t : ℝ × ℝ × ℝ × ℝ} (hq : t ∈ qualified D.C G u c E₁ E₂) :
    t.1 < t.2.2.2 ∧ Icc t.1 t.2.2.2 ⊆ U₀ ∩ D.C.positiveTimes := by
  obtain ⟨_,_,_,_,h₁,h₂,h₃,hI,_⟩ := hq.1
  refine ⟨(h₁.trans_le h₂).trans h₃,?_⟩
  intro s hs'
  have hg := (hI hs').1
  have hj' := hj (hs hg)
  have hp := ha.1.1 _ (D.C.tube.1 (D.C.coords _ hj').1).1
  have hcut : 1 / 8 ≤ u s := (hI hs').2
  rw [hu _ hg,le_inv_mul_iff₀ hp,mul_comm] at hcut
  exact ⟨ht ⟨hs hg,hj',hcut⟩,hj',lt_of_lt_of_le (by positivity) hcut⟩

#print axioms qualified_interval

/-- Proposition 6.8 (prop:return). The initial
unit direction belongs to a quarter cap. By the fundamental theorem
of calculus the rest of the interval stays in the full cap. The cap
tests cover the filter and are upward closed within it. -/
theorem cap_family {a : Point D.C.m → ℝ} (ha : a ∈ D.C.accessed)
    (hs : G ⊆ U₁) (hj : U₁ ⊆ D.C.𝓙) (ht : U₁ ∩ D.C.cut a (1 / 8) ⊆ U₀)
    (hu : ∀ t ∈ G, u t = (a (D.C.B t))⁻¹ * D.C.ρ t)
    (hvar : ∀ s ∈ U₀, ∀ t ∈ U₀, s < t → Icc s t ⊆ U₀ →
      (∫ r in s..t, ‖deriv D.C.ω r‖) < ρ / 4)
    (hr : ∀ ν ∈ S, ν.2 = ρ)
    (hcap : {z : Point D.C.k | ‖z‖ = 1} = ⋃ ν ∈ S, D.capAt (ν.1, ν.2 / 4))
    (hret : ∀ T ∈ D.C.𝓓, ∃ t ∈ qualified D.C G u c E₁ E₂, Icc t.1 t.2.2.2 ⊆ T) :
    let F := capTimes D U₀ G u c E₁ E₂
    D.C.𝓓 = ⋃ ν ∈ S, F ν ∧
      ∀ ν ∈ S, ∀ T ∈ F ν, ∀ T' ∈ D.C.𝓓, T ⊆ T' → T' ∈ F ν := by
  intro F
  constructor
  · ext T
    constructor
    · intro hT
      obtain ⟨t,hq,hsub⟩ := hret T hT
      obtain ⟨hlt,hi⟩ := qualified_interval D ha hs hj ht hu hq
      have h₁ := hi (left_mem_Icc.mpr hlt.le)
      have h₄ := hi (right_mem_Icc.mpr hlt.le)
      have hv := hvar _ h₁.1 _ h₄.1 hlt (hi.trans inter_subset_left)
      have hunit : D.C.ω t.1 ∈ {z : Point D.C.k | ‖z‖ = 1} :=
        (Comparison.direction D.C h₁.2).2.2
      rw [hcap] at hunit
      obtain ⟨ν,hν,_,hd⟩ := mem_iUnion₂.mp hunit
      refine mem_iUnion₂.mpr ⟨ν,hν,hT,t,hq,?_⟩
      intro s hsi
      refine ⟨⟨hsub hsi,(hi hsi).1⟩,(Comparison.direction D.C (hi hsi).2).2.2,?_⟩
      have hdist := (Height.arc D.C (hi.trans inter_subset_right) hsi).trans_lt hv
      have hnear : ‖D.C.ω t.1 - ν.1‖ ≤ ν.2 / 4 := hd
      exact (norm_sub_le_norm_sub_add_norm_sub _ (D.C.ω t.1) _).trans
        (by linarith [hr _ hν,norm_nonneg (D.C.ω t.1 - ν.1)])
    · intro hT
      obtain ⟨_,_,h⟩ := mem_iUnion₂.mp hT
      exact h.1
  · rintro ν _ T ⟨_,t,hq,hI⟩ T' hT' hsub
    exact ⟨hT',t,hq,hI.trans (inter_subset_inter_left _ (inter_subset_inter_left _ hsub))⟩

#print axioms cap_family

end DefinableGradient.Polar.Exclusion
