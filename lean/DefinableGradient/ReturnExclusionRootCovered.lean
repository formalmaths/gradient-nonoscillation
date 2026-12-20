module

public import DefinableGradient.ReturnExclusionRootComponents
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), the common component over the entire closed annulus -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data)

open Bands Return
local notation "𝔸" => Icc (1 / 2 : ℝ) 1
variable (D : CapData) {ν : Point D.C.k × ℝ}
    {O : Set (Point (D.C.m + 1))} {l : ℕ} {I : Fin l → Point (D.C.m + 1) → Set ℝ}
    {U W : Set (Point D.C.m)} {ζ : Point D.C.m × ℝ → Point (D.C.m + 1)}
    {E₁ E₂ : Point D.C.m → ℝ} {c : ℝ → Point D.C.m} {r u : ℝ → ℝ} {V U₀ G : Set ℝ}

/-- Proposition 6.8 (prop:return), eq:return-covered. Compare the
quarter and unit contacts on each of the two legs. The annular
inequalities on the original times apply whenever the disk radius is
in the closed annulus. Lemma 6.2 then gives the same component index
on the full closed radial cylinder. -/
theorem covered (hν : ν ∈ D.parameters)
    (hO : O ∈ D.C.polarFamily) (ho : IsOpen O)
    (hW : W ∈ D.C.baseFamily) (hw : IsOpen W) (hs : W ⊆ U)
    (hcomp : (∀ i, ∀ y ∈ O, Convex ℝ (I i y) ∧ I i y ⊆ D.energies (D.capAt ν) y) ∧
      (∀ i, DefProduct D.C.S {z : Point (D.C.m + 1) × ℝ | z.1 ∈ O ∧ z.2 ∈ I i z.1}) ∧
      ∀ J ⊆ times D.C O ∩ D.C.ω ⁻¹' D.capAt ν, Convex ℝ J → J.Nonempty →
        ∃ i, ∀ t ∈ J, D.C.energy t ∈ I i (D.C.Q t))
    (hζ : MapsTo ζ (W ×ˢ 𝔸) D.C.polarDomain ∧ Cap.DefGraph D.C.S (W ×ˢ 𝔸) ζ)
    (he₁ : ContinuousOn E₁ W) (he₂ : ContinuousOn E₂ W)
    (hd₁ : D.C.S.DefScalar W E₁) (hd₂ : D.C.S.DefScalar W E₂)
    (he : ∀ y ∈ W, E₁ y < E₂ y)
    (ht : U₀ ⊆ times D.C O) (hcap : capTimes D U₀ G u c E₁ E₂ ν = D.C.𝓓)
    (hr : ∀ t ∈ G ∩ u ⁻¹' Icc 0 1, |r t - u t| < 1 / 16 ∧ (u t = 1 → r t = 1))
    (hv : V ⊆ D.C.positiveTimes) (hg : G ∩ u ⁻¹' Icc (1 / 8) 1 ⊆ V)
    (hc : ContinuousOn c V) (hm : MapsTo c V W)
    (hrc : ContinuousOn r V) (hrm : MapsTo r V (Icc 0 1))
    (htr : ∀ A ∈ D.C.baseFamily, (V ∩ c ⁻¹' A) ∪ (D.C.J \ V) ∈ D.C.𝓓)
    (hQ : ∀ t ∈ V, r t ∈ 𝔸 → D.C.Q t = ζ (c t, r t) ∧ 3 / 8 < u t ∧ u t ≤ 1) :
    ∃ i, ∃ W' ∈ {A ∈ D.C.baseFamily | A ⊆ U}, IsOpen W' ∧ W' ⊆ W ∧
      ∀ y ∈ W', ∀ R ∈ 𝔸, ζ (y,R) ∈ O ∧ Icc (E₁ y) (E₂ y) ⊆ I i (ζ (y,R)) ∧
        I i (ζ (y,R)) ⊆ D.energies (D.capAt ν) (ζ (y,R)) := by
  have hexc := cap_excursion D hcap (L := u ⁻¹' Icc 0 1) inter_subset_right
  have harcs (T) (hT : T ∈ D.C.𝓓) :
      ∃ t₁ ∈ V, ∃ t₂ ∈ V, ∃ t₃ ∈ V, ∃ t₄ ∈ V,
      t₁ < t₂ ∧ t₂ ≤ t₃ ∧ t₃ < t₄ ∧
      Icc t₁ t₄ ⊆ T ∩ (times D.C O ∩ D.C.ω ⁻¹' D.capAt ν) ∧
      max (r t₁) (r t₄) < 1/2 ∧ r t₂ = 1 ∧ r t₃ = 1 ∧
      Icc t₁ t₂ ⊆ V ∧ Icc t₃ t₄ ⊆ V ∧
      (∀ s ∈ Icc t₁ t₂ ∩ r ⁻¹' 𝔸, D.C.energy s < E₁ (c s)) ∧
      (∀ s ∈ Icc t₃ t₄ ∩ r ⁻¹' 𝔸, E₂ (c s) < D.C.energy s) := by
    obtain ⟨t₁,h₁,t₂,h₂,t₃,h₃,t₄,h₄,h₁₂,h₂₃,h₃₄,hI,hi,hv₁,hv₄,hv₂,hv₃,hl,hh⟩ := hexc T hT
    have hs' : Icc t₁ t₂ ∪ Icc t₃ t₄ ⊆ Icc t₁ t₄ :=
      union_subset (Icc_subset_Icc le_rfl (h₂₃.trans h₃₄.le))
        (Icc_subset_Icc (h₁₂.le.trans h₂₃) le_rfl)
    have hV : Icc t₁ t₂ ∪ Icc t₃ t₄ ⊆ V :=
      fun _ h ↦ hg ⟨(hI (hs' h)).1.1.2,hi h⟩
    have hleft := subset_union_left.trans hV
    have hright := subset_union_right.trans hV
    refine ⟨t₁,hleft (left_mem_Icc.mpr h₁₂.le),t₂,hleft (right_mem_Icc.mpr h₁₂.le),
      t₃,hright (left_mem_Icc.mpr h₃₄.le),t₄,hright (right_mem_Icc.mpr h₃₄.le),
      h₁₂,h₂₃,h₃₄,?_,?_,(hr _ h₂).2 hv₂,(hr _ h₃).2 hv₃,hleft,hright,?_,?_⟩
    · exact fun _ h ↦ ⟨(hI h).1.1.1,ht (hI h).1.2,(hI h).2⟩
    · exact max_lt (by linarith [(abs_lt.mp (hr _ h₁).1).2])
        (by linarith [(abs_lt.mp (hr _ h₄).1).2])
    · intro s h
      obtain ⟨_,hs₁,hs₂⟩ := hQ s (hleft h.1) h.2
      exact hl s ⟨h.1,hs₁.le,hs₂⟩
    · intro s h
      obtain ⟨_,hs₁,hs₂⟩ := hQ s (hright h.1) h.2
      exact hh s ⟨h.1,hs₁.le,hs₂⟩
  obtain ⟨i,W',hW',ho',hsub,hres⟩ := both_legs_original (bandCap D hν) O hO W hW ho hw
    l I hcomp.1 hcomp.2.1 hcomp.2.2 ζ hζ.1 hζ.2 E₁ E₂ he₁ he₂ hd₁ hd₂ he V hv
    c r hc hm hrc hrm (fun t h h' ↦ (hQ t h h').1) htr harcs
  exact ⟨i,W',⟨hW',hsub.trans hs⟩,ho',hsub,hres⟩

#print axioms covered

end DefinableGradient.Polar.Exclusion
