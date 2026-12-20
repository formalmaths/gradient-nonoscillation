module

public import DefinableGradient.ReturnExclusionRootCaps
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), a single cap for every late test -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data)

open Bands
variable (D : CapData) {U₀ G L : Set ℝ} {u : ℝ → ℝ}
    {c : ℝ → Point D.C.m} {E₁ E₂ : Point D.C.m → ℝ}
    {S : Set (Point D.C.k × ℝ)}

/-- Proposition 6.8 (prop:return). If every cap
missed a filter member, the intersection of the finitely many missed
members would lie in one of the cap families, contradicting upward
closure of that family. -/
theorem fixed_cap (hf : S.Finite) (hn : S.Nonempty)
    (h : let F := capTimes D U₀ G u c E₁ E₂
      D.C.𝓓 = ⋃ ν ∈ S, F ν ∧
        ∀ ν ∈ S, ∀ T ∈ F ν, ∀ T' ∈ D.C.𝓓, T ⊆ T' → T' ∈ F ν) :
    ∃ ν ∈ S, capTimes D U₀ G u c E₁ E₂ ν = D.C.𝓓 := by
  classical
  let F := capTimes D U₀ G u c E₁ E₂
  by_contra! hbad
  have hmiss (ν : S) : ∃ T ∈ D.C.𝓓, T ∉ F ν.val :=
    not_subset.mp (fun hs ↦ hbad _ ν.property (Subset.antisymm (fun _ h ↦ h.1) hs))
  choose T hT hnot using hmiss
  let : Fintype S := hf.fintype
  obtain ⟨A,hA,_,ha⟩ := D.C.time.restrictFinite D.C.time.self_mem T hT Finset.univ
  have hi : (⋂ i, T i) ∈ D.C.𝓓 := by
    obtain ⟨ν,hν⟩ := hn
    let i : S := ⟨ν,hν⟩
    exact D.C.time.upward hA (subset_iInter fun j ↦ ha j (Finset.mem_univ j))
      ((iInter_subset T i).trans (D.C.time.domain (hT i)))
  obtain ⟨ν,hν,hf'⟩ := mem_iUnion₂.mp (h.1 ▸ hi : (⋂ i, T i) ∈ ⋃ ν ∈ S, F ν)
  let i : S := ⟨ν,hν⟩
  exact hnot i (h.2 ν hν _ hf' _ (hT i) (iInter_subset T i))

#print axioms fixed_cap

/-- Proposition 6.8 (prop:return), eq:return-excursion, eq:return-cross,
eq:return-low and eq:return-high. Read off the qualified excursion for
each filter member. The two legs stay above 1/8 by the full-interval
test and below or at 1 by their membership in the restricted time set. -/
theorem cap_excursion {ν : Point D.C.k × ℝ}
    (hν : capTimes D U₀ G u c E₁ E₂ ν = D.C.𝓓)
    (hg : G ∩ u ⁻¹' Icc 0 1 ⊆ L) :
    ∀ T ∈ D.C.𝓓, ∃ t₁ ∈ G ∩ L, ∃ t₂ ∈ G ∩ L, ∃ t₃ ∈ G ∩ L, ∃ t₄ ∈ G ∩ L,
      t₁ < t₂ ∧ t₂ ≤ t₃ ∧ t₃ < t₄ ∧
      Icc t₁ t₄ ⊆ T ∩ G ∩ U₀ ∩ D.C.ω ⁻¹' D.capAt ν ∧
      Icc t₁ t₂ ∪ Icc t₃ t₄ ⊆ u ⁻¹' Icc (1 / 8) 1 ∧
      u t₁ = 1 / 4 ∧ u t₄ = 1 / 4 ∧ u t₂ = 1 ∧ u t₃ = 1 ∧
      (∀ t ∈ Icc t₁ t₂ ∩ u ⁻¹' Icc (3 / 8) 1, D.C.energy t < E₁ (c t)) ∧
      (∀ t ∈ Icc t₃ t₄ ∩ u ⁻¹' Icc (3 / 8) 1, E₂ (c t) < D.C.energy t) := by
  intro T hT
  rw [← hν] at hT
  obtain ⟨_,⟨t₁,t₂,t₃,t₄⟩,⟨⟨h₁,h₂,h₃,h₄,h₁₂,h₂₃,h₃₄,hI,hv₁,hv₄,hv₂,hv₃,hi⟩,hl,hr⟩,hsub⟩ :=
    hT
  have hs : Icc t₁ t₂ ∪ Icc t₃ t₄ ⊆ Icc t₁ t₄ :=
    union_subset (Icc_subset_Icc le_rfl (h₂₃.trans h₃₄.le))
      (Icc_subset_Icc (h₁₂.le.trans h₂₃) le_rfl)
  refine ⟨t₁,⟨h₁.1,hg h₁⟩,t₂,⟨h₂.1,hg h₂⟩,t₃,⟨h₃.1,hg h₃⟩,t₄,⟨h₄.1,hg h₄⟩,
    h₁₂,h₂₃,h₃₄,?_,?_,hv₁,hv₄,hv₂,hv₃,?_,?_⟩
  · exact fun _ ht ↦ ⟨⟨⟨(hsub ht).1.1,(hI ht).1⟩,(hsub ht).1.2⟩,(hsub ht).2⟩
  · exact fun _ ht ↦ ⟨(hI (hs ht)).2,(hi ht).2.2⟩
  · exact fun t ht ↦ hl t ⟨ht.1,hi (Or.inl ht.1),ht.2⟩
  · exact fun t ht ↦ hr t ⟨ht.1,hi (Or.inr ht.1),ht.2⟩

#print axioms cap_excursion

end DefinableGradient.Polar.Exclusion
