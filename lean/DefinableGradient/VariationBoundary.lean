module

public import DefinableGradient.VariationFrontier

import Mathlib.Tactic.Linarith

/-! # The boundary of the selected incidence set -/

@[expose] public section
noncomputable section
namespace DefinableGradient

open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace Observations
open Blocks Annular

/-- Corollary 8.5 (nri:variation). The union of the selected
half-intervals is itself convex and contains their common base. -/
theorem sides_convex (C : Clock) {s : ℝ} (hs : s ∈ interior C.I) :
    s ∈ sides C s ∧ Convex ℝ (sides C s) := by
  obtain ⟨z, hz⟩ := C.hZ.1
  have h : s ∈ sides C s := ⟨interior_subset hs, z, hz, by simp⟩
  refine ⟨h, convex_iff_ordConnected.mpr ⟨?_⟩⟩
  rintro a ⟨ha, u, hu, hu'⟩ b ⟨hb, v, hv, hv'⟩ t ⟨hat, htb⟩
  refine ⟨C.hI.1.ordConnected.out ha hb ⟨hat, htb⟩, ?_⟩
  rcases le_total t s with h|h
  · refine ⟨u, hu, ?_⟩
    rcases C.hZ.2 _ hu with rfl|rfl <;> linarith
  · refine ⟨v, hv, ?_⟩
    rcases C.hZ.2 _ hv with rfl|rfl <;> linarith

/-- Corollary 8.5 (nri:variation). A frontier point of an interval
must be one of its two endpoints, even for unbounded intervals. -/
theorem ends {I : Set ℝ} (h : Convex ℝ I) :
    frontier I ⊆ {sInf I, sSup I} := by
  intro t ht
  by_cases h₁ : t ∈ lowerBounds I
  · exact Or.inl ((isGLB_of_mem_closure h₁ ht.1).sInf_eq).symm
  by_cases h₂ : t ∈ upperBounds I
  · exact Or.inr ((isLUB_of_mem_closure h₂ ht.1).sSup_eq).symm
  have low : ∃ a ∈ I, a < t := by
    by_contra! he
    exact h₁ (fun _ ha ↦ he _ ha)
  have high : ∃ b ∈ I, t < b := by
    by_contra! he
    exact h₂ (fun _ hb ↦ he _ hb)
  obtain ⟨a, ha, hat⟩ := low
  obtain ⟨b, hb, htb⟩ := high
  exact (ht.2 (mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (Icc_mem_nhds hat htb) (h.ordConnected.out ha hb)))).elim

/-- Corollary 8.5 (nri:variation). The at most
two sides have finite interior boundary. Add the at most four
possible endpoints of H and I before intersecting with the target. -/
theorem finite_boundary (C : Clock) {A : Set (Point C.n)} (ha : A ⊆ C.U)
    (hA : C.S.DefSet A) (hm : C.S.DefMatrix C.U C.M) (hlip : LocallyLipschitzOn C.U C.M)
    {s : ℝ} (hs : s ∈ interior C.I) :
    (frontier (sides C s) ∪ (C.I \ interior C.I)).ncard ≤ 4 ∧
    (frontier ((C.I ∩ C.θ ⁻¹' A) ∩ sides C s)).Finite := by
  let H := sides C s
  let B := frontier H ∪ (C.I \ interior C.I)
  obtain ⟨_, hc⟩ := sides_convex C hs
  let D := ({sInf H, sSup H} ∪ {sInf C.I, sSup C.I} : Set ℝ)
  have hb : B ⊆ D := union_subset_union (ends hc)
    (fun _ h ↦ ends C.hI.1 ⟨subset_closure h.1, h.2⟩)
  have hf : D.Finite := (finite_singleton _ |>.insert _).union ((finite_singleton _).insert _)
  have hpair (a b : ℝ) : ({a, b} : Set ℝ).ncard ≤ 2 := by
    simpa only [ncard_singleton] using ncard_insert_le a {b}
  refine ⟨(ncard_le_ncard hb hf).trans ((ncard_union_le _ _).trans (Nat.add_le_add
    (hpair _ _) (hpair _ _))), ?_⟩
  have hz : C.Z ⊆ ({-1, 1} : Set ℝ) := fun _ h ↦ C.hZ.2 _ h
  have hfin := ((finite_singleton _).insert _).subset hz
  apply ((hfin.biUnion (fun z h ↦ side_boundary C ha hA hm hlip hs h)).union
    (hf.subset hb)).subset
  intro t ht
  rcases frontier_inter_subset _ _ ht with ⟨ht', hcl⟩|⟨_, h⟩
  · by_cases h : t ∈ interior H
    · obtain ⟨hi, z, hz, hz'⟩ := interior_subset h
      by_cases hti : t ∈ interior C.I
      · exact Or.inl (mem_biUnion hz ⟨ht', hti, hz'⟩)
      · exact Or.inr (Or.inr ⟨hi, hti⟩)
    · exact Or.inr (Or.inl ⟨hcl, h⟩)
  · exact Or.inr (Or.inl h)

#print axioms sides_convex
#print axioms ends
#print axioms finite_boundary

end Observations

end DefinableGradient
