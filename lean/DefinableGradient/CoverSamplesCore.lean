module

public import DefinableGradient.ScalarChoice
import Mathlib.Analysis.Convex.Topology

/-! # A canonical point of each component of a vertical slice -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Cover
open Formula

/-- Lemma 2.37 (pre:cover). Within an interval, retain the points
whose squared height differs from the infimum by at most one. -/
def sampleCore (I : Set ℝ) : Set ℝ := {t ∈ I | ∀ v ∈ I, t ^ 2 ≤ v ^ 2 + 1}

/-- Lemma 2.37 (pre:cover). The retained interval is bounded and nonempty
even for unbounded intervals and intervals missing one or both endpoints. -/
theorem sampleCore_bounds {I : Set ℝ} (hn : I.Nonempty) :
    (sampleCore I).Nonempty ∧ Bornology.IsBounded (sampleCore I) := by
  let A := (fun x : ℝ ↦ x ^ 2) '' I
  have ha : A.Nonempty := hn.image _
  have hb : BddBelow A := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact sq_nonneg _
  obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt ha
    (show sInf A < sInf A + 1 from lt_add_one _)
  refine ⟨⟨x, hx, fun y hy ↦ hlt.le.trans
    (add_le_add_left (csInf_le hb (mem_image_of_mem _ hy)) 1)⟩, ?_⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (x ^ 2 + 1), ?_⟩
  intro t ht
  rw [Real.norm_eq_abs]
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact ht.2 x hx)

/-- Lemma 2.37 (pre:cover). The cutoff preserves convexity. -/
theorem sampleCore_convex {I : Set ℝ} (hc : Convex ℝ I) : Convex ℝ (sampleCore I) := by
  apply convex_iff_ordConnected.mpr
  apply ordConnected_iff.mpr
  intro x hx y hy _ t ht
  refine ⟨hc.ordConnected.out hx.1 hy.1 ht, fun v hv ↦ ?_⟩
  rcases le_total 0 t with h | h
  · refine le_trans (sq_le_sq.mpr ?_) (hy.2 v hv)
    rw [abs_of_nonneg h]
    exact ht.2.trans (le_abs_self _)
  · refine le_trans (sq_le_sq.mpr ?_) (hx.2 v hv)
    rw [abs_of_nonpos h]
    exact (neg_le_neg ht.1).trans (neg_le_abs _)

/-- Lemma 2.37 (pre:cover). Membership in the same vertical component
is equivalent to containing all heights between the two arguments. -/
theorem component_iff {A : Set ℝ} {t y : ℝ} :
    y ∈ connectedComponentIn A t ↔ uIcc t y ⊆ A := by
  constructor
  · intro hy
    have ht := connectedComponentIn_nonempty_iff.mp (show (connectedComponentIn A t).Nonempty
      from ⟨y, hy⟩)
    exact (isPreconnected_connectedComponentIn.convex.ordConnected.uIcc_subset
      (mem_connectedComponentIn ht) hy).trans (connectedComponentIn_subset _ _)
  · intro hs
    exact isPreconnected_uIcc.subset_connectedComponentIn left_mem_uIcc hs right_mem_uIcc

/-- Lemma 2.37 (pre:cover). Apply bounded scalar choice to the truncated
component. The component is determined intrinsically by any of its heights. -/
def sampleSet (A : Set ℝ) : Set ℝ :=
  {y ∈ A | Chosen (sampleCore (connectedComponentIn A y)) y}

/-- Lemma 2.37 (pre:cover). Each nonempty component contains a sample,
and the interval to that sample stays in the original slice. -/
theorem sampleSet_meets {A : Set ℝ} {t : ℝ} (ht : t ∈ A) :
    ∃ y ∈ sampleSet A, uIcc t y ⊆ A := by
  let I := connectedComponentIn A t
  have hn : I.Nonempty := ⟨t, mem_connectedComponentIn ht⟩
  obtain ⟨h₁, h₂⟩ := sampleCore_bounds hn
  have hc : Convex ℝ (sampleCore I) :=
    sampleCore_convex isPreconnected_connectedComponentIn.convex
  have hf : FiniteConvexUnion (sampleCore I) :=
    ⟨{sampleCore I}, finite_singleton _, by simp [hc], by simp⟩
  obtain ⟨y, hy, hchoice⟩ := (choose_scalar h₁ h₂ hf).1
  have hy' : y ∈ connectedComponentIn A t := hy.1
  refine ⟨y, ⟨connectedComponentIn_subset _ _ hy', ?_⟩, component_iff.mp hy'⟩
  rw [← connectedComponentIn_eq hy']
  exact hchoice

/-- Lemma 2.37 (pre:cover). A sample is unique on each convex subset
of the slice. A finite union of convex sets therefore has finitely many samples. -/
theorem sampleSet_finite {A : Set ℝ} (hf : FiniteConvexUnion A) : (sampleSet A).Finite := by
  obtain ⟨P, hp, hc, hP⟩ := hf
  have hi (I : Set ℝ) (hI : I ∈ P) : (I ∩ sampleSet A).Finite := by
    apply Set.Subsingleton.finite
    intro y hy z hz
    have hs : I ⊆ A := hP ▸ subset_sUnion_of_mem hI
    have he := connectedComponentIn_eq
      ((hc I hI).isPreconnected.subset_connectedComponentIn hy.1 hs hz.1)
    exact chosen_unique hy.2.2 (by rw [he]; exact hz.2.2)
  apply (hp.biUnion hi).subset
  intro t ht
  obtain ⟨I, hI, htI⟩ := (show t ∈ ⋃₀ P by rw [hP]; exact ht.1)
  exact mem_biUnion hI ⟨htI, ht⟩

#print axioms sampleCore
#print axioms sampleCore_bounds
#print axioms sampleCore_convex
#print axioms component_iff
#print axioms sampleSet
#print axioms sampleSet_meets
#print axioms sampleSet_finite
end DefinableGradient.Cover
