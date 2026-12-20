module

public import DefinableGradient.Frontier
public import DefinableGradient.Blocks
public import Mathlib.Analysis.Real.Cardinality

/-! # Dimension in a countable family of definable fibers -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Boundary
open OMinimal Time Blocks

/-- Lemma 2.30 (lem:complete, dimension theorem).
In a countable covering of an interval by one-dimensional definable
sets, one piece contains a rational subinterval. Otherwise the convex
pieces intersect the interval in at most one point each. -/
theorem interval_cover {ι : Type} [Countable ι] {a b : ℝ} (hab : a < b)
    (E : ι → Set ℝ) (hd : ∀ i, FiniteConvexUnion (E i))
    (hc : ∀ x ∈ Ioo a b, ∃ i, x ∈ E i) :
    ∃ i, ∃ p q : ℚ, p < q ∧ Ioo (p : ℝ) q ⊆ Ioo a b ∩ E i := by
  by_contra hn
  have hf (i : ι) : (Ioo a b ∩ E i).Finite := by
    obtain ⟨D, hf, hv, he⟩ := hd i
    have hs (K) (hk : K ∈ D) : (Ioo a b ∩ K).Subsingleton := by
      have hh (x y : ℝ) (hx : x ∈ Ioo a b ∩ K) (hy : y ∈ Ioo a b ∩ K) (h : x < y) :
          False := by
        obtain ⟨p, hxp, hpy⟩ := exists_rat_btwn h
        obtain ⟨q, hpq, hqy⟩ := exists_rat_btwn hpy
        refine hn ⟨i, p, q, by exact_mod_cast hpq, ?_⟩
        intro t ht
        have hxy : t ∈ Icc x y := ⟨(hxp.trans ht.1).le, (ht.2.trans hqy).le⟩
        rw [← he]
        exact ⟨(convex_Ioo a b).ordConnected.out hx.1 hy.1 hxy,
          mem_sUnion.mpr ⟨K, hk, (hv K hk).ordConnected.out hx.2 hy.2 hxy⟩⟩
      intro x hx y hy
      exact le_antisymm (le_of_not_gt (hh y x hy hx)) (le_of_not_gt (hh x y hx hy))
    apply (hf.biUnion (t := fun K ↦ Ioo a b ∩ K) (fun K hk ↦ (hs K hk).finite)).subset
    rw [← he]
    rintro x ⟨hx, K, hk, hxk⟩
    exact mem_biUnion hk ⟨hx, hxk⟩
  apply hab.not_ge
  apply Cardinal.Real.Ioo_countable_iff.mp
  apply (countable_iUnion fun i ↦ (hf i).countable).mono
  intro x hx
  obtain ⟨i, hi⟩ := hc x hx
  exact mem_iUnion.mpr ⟨i, hx, hi⟩

/-- Lemma 2.30 (lem:complete). Express a whole vertical interval
in a fiber by taking the complement of a coordinate projection. -/
theorem interval_test {S : OMinimal} {m : ℕ} {E : Set (Point (m + 1))}
    (hd : S.DefSet E) (a b : ℝ) :
    S.DefSet {x | ∀ t ∈ Ioo a b, splitHomeo m (x, t) ∈ E} := by
  convert S.complement (projected S (S.complement hd) (convex_Ioo a b)) using 1
  ext x
  constructor
  · rintro h ⟨⟨y, t⟩, ⟨ht, _, hi⟩, rfl⟩
    exact ht (h t hi)
  · intro hn t ht
    exact by_contra fun h ↦ hn ⟨(x, t), ⟨h, mem_univ _, ht⟩, rfl⟩

#print axioms interval_cover
#print axioms interval_test

end DefinableGradient.Boundary
