module

public import DefinableGradient.CoverCellPrefix
public import DefinableGradient.CoverRank

/-! # The geometric part of the graph cover after decomposition -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Cover

variable {n j r : ℕ} {S : OMinimal} {E : Set (Point n)}

/-- Lemma 2.37 (pre:cover). Bound the number of free coordinates in a
rotated cell by the dimension measured in the original coordinates. -/
theorem Cell.rank_bound {T : Set (Point n)} (hc : Cell T r)
    (R : Point n ≃ₗᵢ[ℝ] Point n) (ht : ∀ x, R x ∈ T → x ∈ E)
    (he : dimension E ≤ (j : EReal)) : r ≤ j := by
  have hs : R.symm '' T ⊆ E := by
    rintro _ ⟨y,hy,rfl⟩
    exact ht _ (by rwa [R.apply_symm_apply])
  obtain ⟨V,f,ho,hv,hf,hmap,hi⟩ := (patch_rotate hc.patch_control.1 R.symm).mono hs
  have h := (parametrized_dimension ho hv hf hmap hi).trans he
  exact_mod_cast h

/-- Lemma 2.37 (pre:cover), alternative proof after the nonparametric
L-regular decomposition in Kurdyka–Parusiński Proposition 1.4. No
quasi-convexity, dimension theorem or inverse projection bound is an input. -/
theorem cover_of_cells (hj : j < n) (he : dimension E ≤ (j : EReal))
    {P : Set ((Point n ≃ₗᵢ[ℝ] Point n) × Set (Point n))} (hp : P.Finite)
    (hc : ∀ x, x ∈ E ↔ ∃ q ∈ P, q.1 x ∈ q.2)
    (hd : ∀ q ∈ P, S.DefSet q.2 ∧ ∃ r : ℕ, Cell q.2 r) :
    ∃ (p : ℕ+) (R : Fin p → Point n ≃ₗᵢ[ℝ] Point n) (h : Fin p → Point j → Point (n - j)),
      (∀ i, S.DefMap univ (h i) ∧ ∃ C, LipschitzWith C (h i)) ∧
      ∀ x ∈ E, ∃ i u, SplitCoords (R i x) u (h i u) := by
  refine assemble hj hp (fun x ↦ (hc x).mp) ?_
  intro q hq
  obtain ⟨hdef,r,hcell⟩ := hd q hq
  have hr := hcell.rank_bound q.1 (fun x h ↦ (hc x).mpr ⟨q,hq,h⟩) he
  obtain ⟨F,K,hf,hk,hb⟩ := hcell.bounds
  obtain ⟨_,_,_,hv,_,ht,_⟩ := hcell.patch_control.1
  obtain ⟨x,hx⟩ := hv
  exact ⟨hdef,⟨_,ht hx⟩,F,K,hf.trans hr,hk,hb⟩

#print axioms Cell.rank_bound
#print axioms cover_of_cells

end DefinableGradient.Cover
