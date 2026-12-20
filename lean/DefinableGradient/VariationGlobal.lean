module

public import DefinableGradient.VariationCells
public import DefinableGradient.VariationEnd
public import DefinableGradient.ObservationOriginalBlock

/-! # Global incidence and the induced partition -/

@[expose] public section
noncomputable section
namespace DefinableGradient

open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace Observations
open Blocks Annular

open Minimum

/-- Corollary 8.5(iii) (nri:variation).
Take all cells contained in the desired incidence set. -/
theorem global_incidence (C : Clock) {s : ℝ} (hs : s ∈ interior C.I)
    {A : Set (Point C.n)} (ha : A ⊆ C.U) (hA : C.S.DefSet A)
    (hm : C.S.DefMatrix C.U C.M) (hlip : LocallyLipschitzOn C.U C.M) :
    ∃ H : Set (Set ℝ), H.Finite ∧ (∀ K ∈ H, K ⊆ C.I ∧ Convex ℝ K) ∧
      (C.I ∩ C.θ ⁻¹' A) ∩ sides C s = ⋃₀ H := by
  let E := (C.I ∩ C.θ ⁻¹' A) ∩ sides C s
  obtain ⟨P, hf, hp, hc⟩ := boundary_cells C.S convex_univ (fun _ : Unit ↦ E)
    (fun _ ↦ (finite_boundary C ha hA hm hlip hs).2)
  refine ⟨{K ∈ P | K ⊆ E}, hf.sep _, fun K hk ↦ ⟨fun _ h ↦ (hk.2 h).1.1,
    (hc K hk.1).1⟩, Subset.antisymm ?_ ?_⟩
  · intro t ht
    obtain ⟨K, ⟨hk, htk⟩, _⟩ := hp.2 t (mem_univ _)
    exact mem_sUnion.mpr ⟨K, ⟨hk, ((hc K hk).2 ()).resolve_right
      (fun hn ↦ disjoint_left.mp hn htk ht)⟩, htk⟩
  · intro t ht
    obtain ⟨K, hk, htk⟩ := mem_sUnion.mp ht
    exact hk.2 htk

/-- Corollary 8.5(iv) (nri:variation).
Use (iii) for each intersection with U and refine all resulting finite
unions simultaneously. This does not require a definable path. -/
theorem time_partition (C : Clock) {s : ℝ} (hs : s ∈ interior C.I)
    (hm : C.S.DefMatrix C.U C.M) (hlip : LocallyLipschitzOn C.U C.M)
    {B : Set (Set (Point C.n))} (hp : IsPartition univ B) (hf : B.Finite)
    (hd : ∀ W ∈ B, C.S.DefSet W) :
    ∃ P : Set (Set ℝ), P.Finite ∧ IsPartition (sides C s) P ∧
      ∀ K ∈ P, Convex ℝ K ∧ ∃ W ∈ B, C.θ '' K ⊆ W := by
  let : Finite B := hf.to_subtype
  have defU (W : B) : C.S.DefSet (W.val ∩ C.U) :=
    Test.conj (P := (· ∈ W.val)) (Q := (· ∈ C.U)) (hd W W.property) C.hU.2
  choose D hD hK he using fun W : B ↦ global_incidence C hs inter_subset_right (defU W) hm hlip
  let : ∀ W, Finite (D W) := fun W ↦ (hD W).to_subtype
  let ι := Σ W : B, ↥(D W)
  have hb (u : ι) : (frontier u.2.val).Finite :=
    ((finite_singleton _).insert _).subset (ends (hK u.1 u.2 u.2.property).2)
  obtain ⟨P, hf, hpart, hc⟩ := boundary_cells C.S (sides_convex C hs).2
    (fun u : ι ↦ u.2.val) hb
  refine ⟨P, hf, hpart, ?_⟩
  intro K hk
  obtain ⟨hsub, t, ht⟩ := hpart.1 K hk
  obtain ⟨W, ⟨hw, htw⟩, _⟩ := hp.2 (C.θ t) (mem_univ _)
  let w : B := ⟨W, hw⟩
  have hi := (hsub ht).1
  have htD : t ∈ ⋃₀ D w := (he w) ▸ (show t ∈
      (C.I ∩ C.θ ⁻¹' (w.val ∩ C.U)) ∩ sides C s from
        ⟨⟨hi, htw, C.hθ.1 hi⟩, hsub ht⟩)
  obtain ⟨L, hl, htl⟩ := mem_sUnion.mp htD
  have hkl : K ⊆ L := ((hc K hk).2 ⟨w, L, hl⟩).resolve_right
    (fun h ↦ disjoint_left.mp h ht htl)
  refine ⟨(hc K hk).1, W, hw, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  have hrD := mem_sUnion.mpr ⟨L, hl, hkl hr⟩
  rw [← he w] at hrD
  exact hrD.1.2.1

#print axioms global_incidence
#print axioms time_partition

end Observations

end DefinableGradient
