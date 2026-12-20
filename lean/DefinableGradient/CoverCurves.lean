module

public import DefinableGradient.CoverDominant
public import DefinableGradient.CoverPlane
public import DefinableGradient.CoverProjection

/-! # The graph cover for all definable sets of dimension at most one -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Cover

variable {n j : ℕ} {E : Set (Point n)} {S : OMinimal}

/-- Lemma 2.37 (pre:cover), the full assertion for j = 1, in any ambient
dimension n > 1. No uniform finiteness or cell decomposition is assumed. -/
theorem one_cover (hn : 1 < n) (hd : S.DefSet E) (he : dimension E ≤ 1) :
    ∃ (p : ℕ+) (R : Fin p → Point n ≃ₗᵢ[ℝ] Point n) (h : Fin p → Point 1 → Point (n - 1)),
      (∀ i, S.DefMap univ (h i) ∧ ∃ C, LipschitzWith C (h i)) ∧
      ∀ x ∈ E, ∃ i u, SplitCoords (R i x) u (h i u) :=
  dominant_cover hn hd (pair_pieces hd he)

/-- Lemma 2.37 (pre:cover), the construction also gives Lipschitz inverse
projections onto any prescribed number of coordinates between 1 and n-1. -/
theorem curve_projections (hj : j < n) (hj' : 1 ≤ j) (hd : S.DefSet E) (he : dimension E ≤ 1) :
    ProjectionPieces S hj E := by
  obtain ⟨T,hT,hc,ht⟩ := comparable_refinement hd (pair_pieces hd he)
  refine ⟨T,hT,hc,?_⟩
  intro D hD
  have hn : 0 < n := zero_lt_one.trans (hj'.trans_lt hj)
  obtain ⟨k,hk⟩ := dominant_coordinate ⟨0,hn⟩ (ht D hD).2
  obtain ⟨R,hr⟩ := dominant_prefix hn hk
  obtain ⟨P,C,hC,hp⟩ := prefix_projection hj (by simpa using hj' :
    ({⟨0,hn⟩} : Finset (Fin n)).card ≤ j) zero_le_one hr
  refine ⟨(ht D hD).1,R.trans P,C,hC,?_⟩
  intro x hx y hy
  have h := hp _ (mem_image_of_mem R hx) _ (mem_image_of_mem R hy)
  rw [← map_sub, ← map_sub, P.norm_map,R.norm_map] at h
  exact h

/-- Lemma 2.37 (pre:cover), apply the verified graph extraction and
extension to the rotated sets, also for an empty family. -/
theorem ProjectionPieces.cover {hj : j < n} (hp : ProjectionPieces S hj E) :
    ∃ (p : ℕ+) (R : Fin p → Point n ≃ₗᵢ[ℝ] Point n) (h : Fin p → Point j → Point (n - j)),
      (∀ i, S.DefMap univ (h i) ∧ ∃ C, LipschitzWith C (h i)) ∧
      ∀ x ∈ E, ∃ i u, SplitCoords (R i x) u (h i u) := by
  classical
  by_cases he : E.Nonempty
  · obtain ⟨P,hP,hc,hd⟩ := hp
    let T := {W ∈ P | W.Nonempty}
    let _ : Fintype T := (hP.subset (show T ⊆ P from fun _ h ↦ h.1)).fintype
    obtain ⟨x,hx⟩ := he
    obtain ⟨W,hw,hxw⟩ := hc x hx
    let _ : Nonempty T := ⟨⟨W,hw,x,hxw⟩⟩
    let p : ℕ+ := ⟨Fintype.card T,Fintype.card_pos⟩
    let e : T ≃ Fin p := Fintype.equivFin T
    have h (i : Fin p) : ∃ (R : Point n ≃ₗᵢ[ℝ] Point n) (H : Point j → Point (n - j)),
        (S.DefMap univ H ∧ ∃ C, LipschitzWith C H) ∧
        ∀ x ∈ (e.symm i).val, ∃ u, SplitCoords (R x) u (H u) := by
      obtain ⟨hdef,R,L,hL,hp⟩ := hd _ (e.symm i).property.1
      obtain ⟨H,hH,hLip,hG⟩ := extend_piece hj (rotate_defSet hdef R)
        ((e.symm i).property.2.image R) hL (by
          rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
          rw [← map_sub,R.norm_map]
          exact hp a ha b hb)
      exact ⟨R,H,⟨hH,hLip⟩,fun y hy ↦ hG _ (mem_image_of_mem R hy)⟩
    choose R H hR hH using h
    refine ⟨p,R,H,hR,?_⟩
    intro y hy
    obtain ⟨V,hV,hyV⟩ := hc y hy
    exact ⟨e ⟨V,hV,y,hyV⟩,hH _ y (by rwa [e.symm_apply_apply])⟩
  · exact finite_cover hj ((not_nonempty_iff_eq_empty.mp he) ▸ Set.finite_empty)

/-- Lemma 2.37 (pre:cover), all valid j for sets of dimension at most one. -/
theorem curve_cover (hj : j < n) (hd : S.DefSet E) (he : dimension E ≤ (j : EReal))
    (h1 : dimension E ≤ 1) :
    ∃ (p : ℕ+) (R : Fin p → Point n ≃ₗᵢ[ℝ] Point n) (h : Fin p → Point j → Point (n - j)),
      (∀ i, S.DefMap univ (h i) ∧ ∃ C, LipschitzWith C (h i)) ∧
      ∀ x ∈ E, ∃ i u, SplitCoords (R i x) u (h i u) := by
  rcases Nat.eq_zero_or_pos j with rfl | h
  · exact finite_cover hj (dimension_zero_finite hd (by simpa using he))
  · exact (curve_projections hj h hd h1).cover

#print axioms one_cover
#print axioms curve_projections
#print axioms ProjectionPieces.cover
#print axioms curve_cover

end DefinableGradient.Cover
