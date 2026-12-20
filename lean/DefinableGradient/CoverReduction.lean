module

public import DefinableGradient.CoverSheets
public import DefinableGradient.CoverClosure
public import DefinableGradient.CoverCylinder
public import DefinableGradient.CoverArcs

/-! # Reduction of the finite graph cover to regular cells over finite fibers -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Cover

open OMinimal

/-- Lemma 2.37 (pre:cover), alternative argument for the codimension-one
step. The geometric hypothesis concerns only finite fibers outside a thin
set of bases. The proof recovers all exceptional points in lower dimensions. -/
theorem hypersurface_step (S : OMinimal)
    (hc : ∀ (m : ℕ), 2 ≤ m → ∀ A : Set (Point (m + 1)), S.DefSet A →
      interior A = ∅ → (∀ u, {t : ℝ | concatenate u (singletonCoord t) ∈ A}.Finite) →
      ∃ (P : Set ((Point (m + 1) ≃ₗᵢ[ℝ] Point (m + 1)) × Set (Point (m + 1))))
        (Z : Set (Point m)), P.Finite ∧
        (∀ q ∈ P, S.DefSet q.2 ∧ q.1.symm '' q.2 ⊆ A ∧ ∃ r, Cell q.2 r) ∧
        S.DefSet Z ∧ interior Z = ∅ ∧
        A ⊆ closure (⋃ q ∈ P, q.1.symm '' q.2) ∪ {z | fstCoord m 1 z ∈ Z}) :
    ∀ (m : ℕ), 1 ≤ m → ∀ E : Set (Point (m + 1)), S.DefSet E → interior E = ∅ →
      ProjectionPieces S (Nat.lt_succ_self m) E := by
  intro m hm
  induction m,hm using Nat.le_induction with
  | base =>
    intro E hd hi
    exact curve_projections (Nat.lt_succ_self 1) le_rfl hd (by simpa using dim_of_empty hi)
  | succ m hm ih =>
    intro E hd hi
    obtain ⟨B,T,hB,hbi,hT,ht,hfin,hs⟩ := thin_part hm.step hd hi
    have hiT : interior T = ∅ := subset_empty_iff.mp ((interior_mono ht).trans hi.subset)
    obtain ⟨P,Z,hP,hcells,hZ,hzi,hcov⟩ := hc (m + 1) (Nat.succ_le_succ hm) T hT hiT hfin
    have hmain := projection_cells (Nat.lt_succ_self (m + 1)) (dim_of_empty hiT) hP hcells
    have hrest := cylinder (ih Z hZ hzi)
    have hthick := cylinder (ih B hB hbi)
    exact (((hmain.closure.union hrest).mono hcov).union hthick).mono hs

/-- Lemma 2.37 (pre:cover). This alternative route assumes the displayed
finite cell extraction. For the direct proof see `graph_cover_original`. -/
theorem graph_cover_of_regular_sheets
    (hc : ∀ S : OMinimal, ∀ (m : ℕ), 2 ≤ m → ∀ A : Set (Point (m + 1)), S.DefSet A →
      interior A = ∅ → (∀ u, {t : ℝ | concatenate u (singletonCoord t) ∈ A}.Finite) →
      ∃ (P : Set ((Point (m + 1) ≃ₗᵢ[ℝ] Point (m + 1)) × Set (Point (m + 1))))
        (Z : Set (Point m)), P.Finite ∧
        (∀ q ∈ P, S.DefSet q.2 ∧ q.1.symm '' q.2 ⊆ A ∧ ∃ r, Cell q.2 r) ∧
        S.DefSet Z ∧ interior Z = ∅ ∧
        A ⊆ closure (⋃ q ∈ P, q.1.symm '' q.2) ∪ {z | fstCoord m 1 z ∈ Z}) :
    GraphCoverStatement := by
  intro S n j E hd he hj
  by_cases hdim : dimension E ≤ 1
  · exact curve_cover hj hd he hdim
  have hhigh : 2 ≤ j := by
    by_contra! h
    have hj' : j ≤ 1 := by omega
    exact hdim (he.trans (by exact_mod_cast hj'))
  exact (projection_descent hj hhigh hd he
    (fun m hm ↦ hypersurface_step S (hc S) m (by omega))).cover

#print axioms hypersurface_step
#print axioms graph_cover_of_regular_sheets

end DefinableGradient.Cover
