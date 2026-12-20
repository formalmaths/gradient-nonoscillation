module

public import DefinableGradient.ReturnFirstIntervals
import Mathlib.Tactic.Linarith

/-! # Lemma 6.1 (lem:return-legs), first and last contacts on an excursion -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.First
open NormalChart Time Excursions

variable {G D : Set ℝ} {u : ℝ → ℝ} {a b : ℝ} {p : ℝ × ℝ}

/-- Lemma 6.1 (lem:return-legs), membership in the set X of eq:legs-times. -/
def times (G : Set ℝ) (u : ℝ → ℝ) (t₁ t₂ t₃ t₄ : ℝ) : Prop :=
  let L := G ∩ u ⁻¹' Icc 0 1
  t₁ ∈ L ∧ t₂ ∈ L ∧ t₃ ∈ L ∧ t₄ ∈ L ∧
  t₁ < t₂ ∧ t₂ ≤ t₃ ∧ t₃ < t₄ ∧ Icc t₁ t₄ ⊆ G ∩ u ⁻¹' Ici (1 / 8) ∧
  u t₁ = 1 / 4 ∧ u t₄ = 1 / 4 ∧ u t₂ = 1 ∧ u t₃ = 1 ∧
  Icc t₁ t₂ ∪ Icc t₃ t₄ ⊆ L

#print axioms times

/-- Lemma 6.1 (lem:return-legs), eq:legs-contacts. Minimize and maximize
the unit contacts, then take the adjacent quarter contacts on the two sides. -/
theorem contacts (hc : ContinuousOn u (Icc a b)) (hB : Icc a b ⊆ D ∩ G)
    (hn : ∀ t ∈ G, 0 ≤ u t) (hp : p ∈ intervals u a b) :
    ∃ t₁ t₂ t₃ t₄, times G u t₁ t₂ t₃ t₄ ∧ Icc t₁ t₄ ⊆ D ∧
      p.1 ≤ t₁ ∧ t₄ ≤ p.2 ∧ Icc p.1 t₁ ⊆ G ∩ u ⁻¹' Icc 0 1 ∧
      Icc t₄ p.2 ⊆ G ∩ u ⁻¹' Icc 0 1 := by
  have sub : Icc p.1 p.2 ⊆ Icc a b := Icc_subset_Icc hp.1.1 hp.2.1.2
  have hcp := hc.mono sub
  have h₀ := hp.2.2.2.1
  have h₅ := hp.2.2.2.2.1
  let T := {t ∈ Icc p.1 p.2 | u t = 1}
  let P := {t ∈ Icc p.1 p.2 | u t = 1 / 4}
  have hT : T.Nonempty := by
    obtain ⟨t,ht,he⟩ := hp.2.2.2.2.2.2
    exact ⟨t,Ioo_subset_Icc_self ht,he⟩
  have hTc : IsCompact T := compact_level hcp 1
  have hPc : IsCompact P := compact_level hcp (1/4)
  obtain ⟨t₂,h₂⟩ := hTc.exists_isLeast hT
  obtain ⟨t₃,h₃⟩ := hTc.exists_isGreatest hT
  have h₂₃ := h₂.2 h₃.1
  have hu₂ : u t₂ = 1 := h₂.1.2
  have hu₃ : u t₃ = 1 := h₃.1.2
  have sl : Icc p.1 t₂ ⊆ Icc p.1 p.2 := Icc_subset_Icc_right h₂.1.1.2
  have sr : Icc t₃ p.2 ⊆ Icc p.1 p.2 := Icc_subset_Icc_left h₃.1.1.1
  have left : (P ∩ Icc p.1 t₂).Nonempty := by
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc h₂.1.1.1 (hcp.mono sl)
      (show 1 / 4 ∈ Icc (u p.1) (u t₂) from ⟨by linarith,by linarith⟩)
    exact ⟨x,⟨sl hx,he⟩,hx⟩
  have right : (P ∩ Icc t₃ p.2).Nonempty := by
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc' h₃.1.1.2 (hcp.mono sr)
      (show 1 / 4 ∈ Icc (u p.2) (u t₃) from ⟨by linarith,by linarith⟩)
    exact ⟨x,⟨sr hx,he⟩,hx⟩
  obtain ⟨t₁,h₁⟩ := (hPc.inter_right isClosed_Icc).exists_isGreatest left
  obtain ⟨t₄,h₄⟩ := (hPc.inter_right isClosed_Icc).exists_isLeast right
  have hu₁ : u t₁ = 1 / 4 := h₁.1.1.2
  have hu₄ : u t₄ = 1 / 4 := h₄.1.1.2
  have h₁₂ := h₁.1.2.2.lt_of_ne (fun he ↦ by rw [he] at hu₁; linarith)
  have h₃₄ := h₄.1.2.1.lt_of_ne (fun he ↦ by rw [he] at hu₃; linarith)
  have h₀₁ := h₁.1.2.1
  have h₄₅ := h₄.1.2.2
  have hs : Icc t₁ t₄ ⊆ Icc p.1 p.2 := Icc_subset_Icc h₀₁ h₄₅
  let L := G ∩ u ⁻¹' Icc 0 1
  have hl : Icc p.1 t₂ ⊆ L := by
    intro x hx
    have hxg := (hB (sub (sl hx))).2
    refine ⟨hxg,hn _ hxg,?_⟩
    by_contra! hx'
    obtain ⟨z,hz,he⟩ := intermediate_value_Icc hx.1
      (hcp.mono (Icc_subset_Icc_right (sl hx).2))
      (show 1 ∈ Icc (u p.1) (u x) from ⟨by linarith,hx'.le⟩)
    have hz' := h₂.2 (show z ∈ T from ⟨⟨hz.1,hz.2.trans (sl hx).2⟩,he⟩)
    have heq := le_antisymm hz.2 (hx.2.trans hz')
    rw [heq] at he
    exact hx'.ne he.symm
  have hr : Icc t₃ p.2 ⊆ L := by
    intro x hx
    have hxg := (hB (sub (sr hx))).2
    refine ⟨hxg,hn _ hxg,?_⟩
    by_contra! hx'
    obtain ⟨z,hz,he⟩ := intermediate_value_Icc' hx.2
      (hcp.mono (Icc_subset_Icc_left (sr hx).1))
      (show 1 ∈ Icc (u p.2) (u x) from ⟨by linarith,hx'.le⟩)
    have hz' := h₃.2 (show z ∈ T from ⟨⟨(sr hx).1.trans hz.1,hz.2⟩,he⟩)
    have heq := le_antisymm hz.1 (hz'.trans hx.1)
    rw [← heq] at he
    exact hx'.ne he.symm
  have hx : Icc t₁ t₄ ⊆ G ∩ u ⁻¹' Ici (1 / 8) := by
    intro x hx
    refine ⟨(hB (sub (hs hx))).2,?_⟩
    rcases (hs hx).1.eq_or_lt with e | h
    · exact (e ▸ h₀ : u x = 1 / 8).ge
    rcases (hs hx).2.eq_or_lt with e | h'
    · exact (e.symm ▸ h₅ : u x = 1 / 8).ge
    exact (hp.2.2.2.2.2.1 x ⟨h,h'⟩).le
  exact ⟨t₁,t₂,t₃,t₄,⟨hl h₁.1.2,hl (right_mem_Icc.mpr h₂.1.1.1),
    hr (left_mem_Icc.mpr h₃.1.1.2),hr h₄.1.2,h₁₂,h₂₃,h₃₄,hx,hu₁,hu₄,hu₂,hu₃,
    union_subset ((Icc_subset_Icc_left h₀₁).trans hl)
      ((Icc_subset_Icc_right h₄₅).trans hr)⟩,fun _ h ↦ (hB (sub (hs h))).1,h₀₁,h₄₅,
    (Icc_subset_Icc_right h₁₂.le).trans hl, (Icc_subset_Icc_left h₃₄.le).trans hr⟩

#print axioms contacts

end DefinableGradient.Return.First
