module

public import DefinableGradient.CoverPrefix
public import DefinableGradient.CoverGraph
public import DefinableGradient.CoverFinite
public import DefinableGradient.BlockRotateRank

/-! # From prefix bounds on finitely many pieces to the global graph cover -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Cover

variable {n j : ℕ} {S : OMinimal} {E : Set (Point n)}

/-- Lemma 2.37 (pre:cover), eq:graph-prefix. The coordinates in F are free. -/
def PrefixBound (E : Set (Point n)) (F : Finset (Fin n)) (K : ℝ) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, ∀ i : Fin n, i ∉ F →
    |x i - y i| ≤ K * ‖toLp 2 (fun t : Fin i.val ↦ (x - y) (t.castLE i.isLt.le))‖

/-- Lemma 2.37 (pre:cover). The new coordinates are
the original rotation followed by the permutation taking B to the front. -/
theorem one_piece (hj : j < n) (U : Point n ≃ₗᵢ[ℝ] Point n)
    (hd : S.DefSet E) (hne : E.Nonempty)
    {F : Finset (Fin n)} (hf : F.card ≤ j) {K : ℝ} (hk : 0 ≤ K) (hb : PrefixBound E F K) :
    ∃ (R : Point n ≃ₗᵢ[ℝ] Point n) (H : Point j → Point (n - j)),
      (S.DefMap univ H ∧ ∃ C, LipschitzWith C H) ∧
      ∀ x, U x ∈ E → ∃ u, SplitCoords (R x) u (H u) := by
  obtain ⟨P,C,hC,hl⟩ := prefix_projection hj hf hk hb
  have hdef := rotate_defSet hd P
  obtain ⟨H,hH,hLip,hgraph⟩ := extend_piece hj hdef (hne.image P) hC
    (by rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩; exact hl x hx y hy)
  exact ⟨U.trans P, H, ⟨hH,hLip⟩, fun x hx ↦ hgraph _ (mem_image_of_mem P hx)⟩

/-- Lemma 2.37 (pre:cover), eq:graph-cover from eq:graph-prefix on the
entire family. A piece of any lower dimension can be used with the same j. -/
theorem assemble (hj : j < n)
    {P : Set ((Point n ≃ₗᵢ[ℝ] Point n) × Set (Point n))} (hp : P.Finite)
    (hc : ∀ x ∈ E, ∃ q ∈ P, q.1 x ∈ q.2)
    (hd : ∀ q ∈ P, S.DefSet q.2 ∧ q.2.Nonempty ∧
      ∃ (F : Finset (Fin n)) (K : ℝ), F.card ≤ j ∧ 0 ≤ K ∧ PrefixBound q.2 F K) :
    ∃ (p : ℕ+) (R : Fin p → Point n ≃ₗᵢ[ℝ] Point n) (h : Fin p → Point j → Point (n - j)),
      (∀ i, S.DefMap univ (h i) ∧ ∃ C, LipschitzWith C (h i)) ∧
      ∀ x ∈ E, ∃ i u, SplitCoords (R i x) u (h i u) := by
  by_cases he : E.Nonempty
  · obtain ⟨x,hx⟩ := he
    obtain ⟨q,hq,_⟩ := hc x hx
    let _ : Fintype P := hp.fintype
    let _ : Nonempty P := ⟨⟨q,hq⟩⟩
    let p : ℕ+ := ⟨Fintype.card P, Fintype.card_pos⟩
    let e : P ≃ Fin p := Fintype.equivFin P
    have h (i : Fin p) : ∃ (R : Point n ≃ₗᵢ[ℝ] Point n) (H : Point j → Point (n - j)),
        (S.DefMap univ H ∧ ∃ C, LipschitzWith C H) ∧
        ∀ x, (e.symm i).val.1 x ∈ (e.symm i).val.2 → ∃ u, SplitCoords (R x) u (H u) := by
      obtain ⟨hdef,hne,F,K,hf,hk,hb⟩ := hd _ (e.symm i).property
      exact one_piece hj _ hdef hne hf hk hb
    choose R H hR hH using h
    refine ⟨p,R,H,hR,?_⟩
    intro z hz
    obtain ⟨a,ha,haz⟩ := hc z hz
    refine ⟨e ⟨a,ha⟩, hH _ z ?_⟩
    rwa [e.symm_apply_apply]
  · exact finite_cover hj ((not_nonempty_iff_eq_empty.mp he) ▸ Set.finite_empty)

#print axioms PrefixBound
#print axioms one_piece
#print axioms assemble

end DefinableGradient.Cover
