module

public import DefinableGradient.VariationSide

import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Tactic.Linarith

/-! # Finiteness of the frontier up to each oriented end -/

@[expose] public section
noncomputable section
namespace DefinableGradient

open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace Observations
open Blocks Annular

variable {E R : Set ℝ}

/-- Corollary 8.5 (nri:variation).
A constant incidence test on an open interval excludes the frontier. -/
theorem decided (ho : IsOpen R) {p : Prop} (h : ∀ t ∈ R, t ∈ E ↔ p) :
    Disjoint R (frontier E) := by
  refine disjoint_left.mpr fun x hx he ↦ ?_
  by_cases hp : p
  · exact he.2 (interior_maximal (fun t ht ↦ (h t ht).mpr hp) ho hx)
  · have hsub : R ⊆ Eᶜ := fun t ht hm ↦ hp ((h t ht).mp hm)
    exact (show x ∈ frontier Eᶜ from by rwa [frontier_compl]).2
      (interior_maximal hsub ho hx)

/-- Corollary 8.5 (nri:variation).
Combine the two punctured neighborhoods. An accumulation point
of the frontier in a compact subset of the interior is impossible. -/
theorem compact_boundary (C : Clock) {A : Set (Point C.n)} (ha : A ⊆ C.U)
    (hA : C.S.DefSet A) (hm : C.S.DefMatrix C.U C.M) (hlip : LocallyLipschitzOn C.U C.M)
    {K : Set ℝ} (hs : K ⊆ interior C.I) (hk : IsCompact K) :
    (frontier (C.I ∩ C.θ ⁻¹' A) ∩ K).Finite := by
  let target := C.I ∩ C.θ ⁻¹' A
  have hloc (l) (hl : l ∈ interior C.I) :
      ∃ γ : ℝ, 0 < γ ∧ Ioo (l-γ) (l+γ) ⊆ interior C.I ∧
        frontier target ∩ Ioo (l-γ) (l+γ) ⊆ {l} := by
    obtain ⟨a, ha', e, _, he⟩ := interior_decision C ha hA hm hlip hl (η := 1) (Or.inr rfl)
    obtain ⟨b, hb, d, _, hd⟩ := interior_decision C ha hA hm hlip hl (η := -1) (Or.inl rfl)
    obtain ⟨r, hr, hrI⟩ := Metric.isOpen_iff.mp isOpen_interior l hl
    rw [Real.ball_eq_Ioo] at hrI
    let γ := min r (min a b)
    have hγ : 0 < γ := lt_min hr (lt_min ha' hb)
    obtain ⟨h₀, h₁, h₂⟩ : γ ≤ r ∧ γ ≤ a ∧ γ ≤ b :=
      ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _)⟩
    have hsub : Ioo (l-γ) (l+γ) ⊆ interior C.I :=
      (Ioo_subset_Ioo (sub_le_sub_left h₀ l) (add_le_add_right h₀ l)).trans hrI
    have hL : Disjoint (Ioo (l-γ) l) (frontier target) := by
      apply decided isOpen_Ioo (p := e = 1)
      rintro t ⟨ht, ht'⟩
      exact he t (hsub ⟨ht, by linarith⟩) (by linarith) (by linarith)
    have hR : Disjoint (Ioo l (l+γ)) (frontier target) := by
      apply decided isOpen_Ioo (p := d = 1)
      rintro t ⟨ht, ht'⟩
      exact hd t (hsub ⟨by linarith, ht'⟩) (by linarith) (by linarith)
    refine ⟨γ, hγ, hsub, ?_⟩
    rintro t ⟨ht, ht₁, ht₂⟩
    rcases lt_trichotomy t l with h|h|h
    · exact (disjoint_left.mp hL ⟨ht₁, h⟩ ht).elim
    · exact h
    · exact (disjoint_left.mp hR ⟨h, ht₂⟩ ht).elim
  by_contra h
  obtain ⟨l, hl, hacc⟩ := hk.isCountablyCompact.exists_accPt_of_infinite inter_subset_right h
  obtain ⟨γ, hγ, _, hcut⟩ := hloc l (hs hl)
  obtain ⟨y, ⟨hy, hy', _⟩, hne⟩ := accPt_iff_nhds.mp hacc _
    (Ioo_mem_nhds (sub_lt_self l hγ) (lt_add_of_pos_right l hγ))
  exact hne (hcut ⟨hy', hy⟩)

/-- Corollary 8.5 (nri:variation).
After the end cutoff the boundary is empty. The compact middle
interval therefore accounts for the whole boundary on this side. -/
theorem side_boundary (C : Clock) {A : Set (Point C.n)} (ha : A ⊆ C.U)
    (hA : C.S.DefSet A) (hm : C.S.DefMatrix C.U C.M) (hlip : LocallyLipschitzOn C.U C.M)
    {s z : ℝ} (hs : s ∈ interior C.I) (hz : z ∈ C.Z) :
    (frontier (C.I ∩ C.θ ⁻¹' A) ∩ {t ∈ interior C.I | 0 ≤ z * (t - s)}).Finite := by
  have hsign := C.hZ.2 z hz
  obtain ⟨a, ha', e, _, he⟩ := (clocks_original C z hz).2.1 A ha hA
  have hzs : z*s ∈ oriented C.I z := ⟨s, hs, rfl⟩
  have ho : IsOpen (oriented C.I z) := by
    rw [C.oriented_eq hz]
    exact isOpen_interior.preimage (continuous_const.mul continuous_id)
  have hmax : max (z*s) a ∈ oriented C.I z := by
    rcases max_choice (z*s) a with h|h <;> rw [h] <;> assumption
  obtain ⟨b, hb, hb'⟩ := Clock.later ho hmax
  obtain ⟨_, hab⟩ := max_lt_iff.mp hb'
  let R := interior C.I ∩ (fun t ↦ z*t) ⁻¹' Ioi b
  have hdec : Disjoint R (frontier (C.I ∩ C.θ ⁻¹' A)) := by
    apply decided (isOpen_interior.inter
      (isOpen_Ioi.preimage (continuous_const.mul continuous_id))) (p := e = 1)
    intro t ht
    have hh := he (z*t) ⟨⟨t, ht.1, rfl⟩, lt_trans hab ht.2⟩
    have heq : hit C.θ A t = e := by simpa only [hit, turn, sign_twice hsign] using hh
    exact (mem_target (interior_subset ht.1)).trans (by rw [heq])
  obtain ⟨hsub, hk, _⟩ := middle_interval C.hI.1 hs hsign
    (show b ∈ OrientedTail (interior C.I) z (z*a) from
      ⟨hb, by rw [sign_twice hsign]; exact hab⟩)
  apply (compact_boundary C ha hA hm hlip hsub hk).subset
  rintro t ⟨ht, hti, hst⟩
  rw [mul_sub] at hst
  exact ⟨ht, sub_nonneg.mp hst, (le_of_not_gt (fun h ↦ disjoint_left.mp hdec ⟨hti, h⟩ ht)).trans
    (le_max_right _ _)⟩

#print axioms decided
#print axioms compact_boundary
#print axioms side_boundary

end Observations

end DefinableGradient
