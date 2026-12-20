module

public import DefinableGradient.ReturnExclusionInputVariation
public import DefinableGradient.AnnulusOriginal

/-! # The width, annulus and augmented observation packet -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Lift

variable (C : Excursions.Data) (L : Field C)
    {O : Set (Point (C.m + 1))} {W₀ : Set (Point C.m)} {U₀ : Set ℝ}
    {q : ℕ+} {j : Point (C.m + 1) → Point q}

include L in
/-- Proposition 6.8 (prop:return, eq:return-input and eq:return-input-bound).
Apply Lemma 4.9 to the common packet on the final open polar member.
Intersect its base window with W₀ and restrict its late times accordingly. -/
theorem input (hU₀ : U₀ ∈ C.exterior) (hO : O ∈ C.polarFamily) (ho : IsOpen O)
    (hW₀ : W₀ ∈ C.baseFamily) (ho₀ : IsOpen W₀)
    (hj : Packet (m := ⟨C.m + 1, Nat.succ_pos _⟩) (p := q) C.S O j) :
    ∃ a ∈ C.accessed, ∃ G ∈ C.𝓓, ∃ W ∈ C.baseFamily, ∃ A ∈ C.baseFamily,
    ∃ Y : Set (Point (C.m + 1)), ∃ f : Point (C.m + 1) → Point (Lift.length C q + 1),
    IsOpen W ∧ IsOpen A ∧ Bornology.IsBounded Y ∧ IsOpen Y ∧ C.S.DefSet Y ∧
    Y ⊆ O ∩ Lift.cylinder A (Ioo 0 1) ∧ Bornology.IsBounded (f '' Y) ∧ C.S.DefMap Y f ∧
    ContDiffOn ℝ 1 f Y ∧ W ⊆ A ∩ W₀ ∧ G ⊆ C.𝓙 ∩ C.B ⁻¹' W ∧ ContDiffOn ℝ 3 a A ∧
    (G ∩ C.cut a (1 / 8) ⊆ U₀ ∧ Recurrent C.J C.𝓓 (C.J \ C.cut a (1 / 16))) ∧
    (HasLimit C.𝓓 C.𝓙 (a ∘ C.B) 0 ∧ Clearance C.S C.𝓓 C.𝓙 C.B (a ∘ C.B)) ∧
    (∀ b ∈ W, ∀ v ∈ Icc (3 / 5 : ℝ) (9 / 10), Lift.pair b (v * a b) ∈ Y) ∧
    (∀ y ∈ Y, f y = Lift.list C j a y) ∧
    ∀ b ∈ W, ∀ v ∈ Icc (3 / 5 : ℝ) (9 / 10), ∀ i,
      a b * ‖dObs f i (Lift.pair b (v * a b))‖ ≤ 1 := by
  obtain ⟨a,ha,G,hG,W,hW,A,hA,Y,f,hw,hoA,hbY,hoY,hdY,hs,hb,hd,hc,hwA,hgw,hca,
    hcut,hlim,hY,he,hdiff,_⟩ :=
    annulus_original C U₀ hU₀ O hO q O hO ho j hj.2.1 hj.1 hj.2.2
  have hW₁ : W ∩ W₀ ∈ C.baseFamily := (families C L).2.2.inter_mem hW hW₀
  refine ⟨a,ha,_,C.time.inter hG hW₁.2.2,_,hW₁,A,hA,Y,f,hw.inter ho₀,hoA,hbY,hoY,hdY,
    hs,hb,hd,hc,fun _ h ↦ ⟨hwA h.1,h.2⟩,inter_subset_right,hca,?_,hlim,?_,he,?_⟩
  · exact ⟨fun _ h ↦ hcut.1 ⟨h.1.1,h.2⟩,hcut.2⟩
  · exact fun b h v hv ↦ (hY b h.1 v hv).2
  · exact fun b h ↦ hdiff b h.1

#print axioms input


end DefinableGradient.Polar.Exclusion
