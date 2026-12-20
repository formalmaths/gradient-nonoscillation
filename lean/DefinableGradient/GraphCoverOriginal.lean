module

public import DefinableGradient.KPApplication
public import DefinableGradient.KPNonparametric

/-! # Finite Lipschitz graph cover by the original argument -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped NNReal
namespace DefinableGradient.KP
open OMinimal Formula Minimum Cover

/-- Lemma 2.37 (pre:cover). Apply the single-set
L-regular cover to the augmented set. Use the height bound, the dimension
estimate, KP Lemma 1.1 for definable standard cells and the chain rule. -/
theorem tight_pieces (S : OMinimal) (n : ℕ+) (j : ℕ)
    (E : Set (Point n)) (hd : S.DefSet E) (he : dimension E ≤ (j : EReal))
    (hj : j < n.val) :
    ∃ P : Set ((Point n ≃ₗᵢ[ℝ] Point n) × Set (Point n)),
      P.Finite ∧ P.Nonempty ∧
      (∀ x, x ∈ insert 0 E ↔ ∃ q ∈ P, q.1 x ∈ q.2) ∧
      ∀ q ∈ P, S.DefSet q.2 ∧ q.2.Nonempty ∧
        ∃ (F : Finset (Fin n)) (A M : ℝ), F.card ≤ j ∧ 1 ≤ A ∧ 1 ≤ M ∧
          ∀ i ∉ F, ∀ x ∈ q.2, ∀ y ∈ q.2, FullArc S A M q.2 x y i := by
  obtain ⟨C,P,hP,hne,hcov,hc⟩ := select_exact proposition14_needed S n j E hd he hj
  refine ⟨P,hP,hne,hcov,?_⟩
  intro q hq
  obtain ⟨hdef,hn,r,hr,hs⟩ := hc q hq
  obtain ⟨F,hF,ha⟩ := hs.arcs hdef
  exact ⟨hdef,hn,F,_,_,hF.trans hr,le_max_left _ _,
    one_le_pow₀ (le_add_of_nonneg_left C.coe_nonneg),ha⟩

#print axioms tight_pieces

end DefinableGradient.KP

namespace DefinableGradient
open KP

/-- Lemma 2.37 (pre:cover). Apply Lemma 2.36 before
telescoping, projecting and using Lemma 2.35 on each nonempty piece. -/
theorem graph_cover_original : GraphCoverStatement := by
  intro S n j E hd he hj
  obtain ⟨P,hP,hne,hcov,hc⟩ := tight_pieces S n j E hd he hj
  have piece (q) (hq : q ∈ P) :
      ∃ (R : Point n ≃ₗᵢ[ℝ] Point n) (H : Point j → Point (n.val - j)),
        (S.DefMap univ H ∧ ∃ C, LipschitzWith C H) ∧
        ∀ x, q.1 x ∈ q.2 → ∃ u, SplitCoords (R x) u (H u) := by
    obtain ⟨hdef,hn,F,A,M,hF,hA,hM,harc⟩ := hc q hq
    let K := A * M
    have hp : Cover.PrefixBound q.2 F K := by
      intro x hx y hy i hi
      obtain ⟨_,_,_,_,_,hk,hl⟩ := (harc i hi x hx y hy).graphK hA
      exact hk.trans hl
    -- Enlarge F, telescope, permute, take the graph and apply 2.35.
    exact Cover.one_piece hj q.1 hdef hn hF
      (mul_nonneg (zero_le_one.trans hA) (zero_le_one.trans hM)) hp
  let _ : Fintype P := hP.fintype
  let _ : Nonempty P := hne.to_subtype
  let p : ℕ+ := ⟨Fintype.card P, Fintype.card_pos⟩
  let e : P ≃ Fin p := Fintype.equivFin P
  choose R H hH hR using (fun i : Fin p ↦ piece _ (e.symm i).property)
  refine ⟨p,R,H,hH,?_⟩
  intro x hx
  obtain ⟨q,hq,hxq⟩ := (hcov x).mp (mem_insert_of_mem _ hx)
  refine ⟨e ⟨q,hq⟩,hR _ x ?_⟩
  rwa [e.symm_apply_apply]

#check @KP.proposition14_needed
#check @KP.tight_pieces
#check @graph_cover_original
#print GraphCoverStatement
#print axioms KP.proposition14_needed
#print axioms graph_cover_original

end DefinableGradient
