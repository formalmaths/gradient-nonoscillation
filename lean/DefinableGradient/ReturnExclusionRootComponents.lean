module

public import DefinableGradient.ReturnExclusionRootLeg
public import DefinableGradient.ReturnBothOriginal
public import DefinableGradient.ReturnExclusionBandCommon
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), restricting the selected cap and radial graph -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data)

open Bands Return Levels.Choice Levels.EnergyBands
local notation "𝔸" => Icc (1 / 2 : ℝ) 1
variable (D : CapData) {ν : Point D.C.k × ℝ}
    {O O' : Set (Point (D.C.m + 1))} {l : ℕ} {I : Fin l → Point (D.C.m + 1) → Set ℝ}

/-- Proposition 6.8 (prop:return), after eq:return-leg-slice. Restrict
the incident pairs to the open base and restrict every interval of
the corresponding cap times. In particular the same index works
throughout each such interval. -/
theorem component_trace (hO : O ∈ D.C.polarFamily) (hs : O ⊆ O')
    (hi : ∀ i, (∀ y ∈ O', (I i y).Nonempty ∧ Convex ℝ (I i y)) ∧
      DefProduct D.C.S {z : Point (D.C.m + 1) × ℝ | z.1 ∈ O' ∧ z.2 ∈ I i z.1})
    (he : ∀ y ∈ O', D.energies (D.capAt ν) y = ⋃ i, I i y)
    (ha : ∀ J : Set ℝ, Convex ℝ J → J ⊆ times D.C O' → J.Nonempty →
      MapsTo D.C.ω J (D.capAt ν) → ∃ i, ∀ t ∈ J, D.C.energy t ∈ I i (D.C.Q t)) :
    (∀ i, ∀ y ∈ O, Convex ℝ (I i y) ∧ I i y ⊆ D.energies (D.capAt ν) y) ∧
    (∀ i, DefProduct D.C.S {z : Point (D.C.m + 1) × ℝ | z.1 ∈ O ∧ z.2 ∈ I i z.1}) ∧
    ∀ J ⊆ times D.C O ∩ D.C.ω ⁻¹' D.capAt ν, Convex ℝ J → J.Nonempty →
      ∃ i, ∀ t ∈ J, D.C.energy t ∈ I i (D.C.Q t) := by
  refine ⟨?_,?_,?_⟩
  · intro i y hy
    rw [he y (hs hy)]
    exact ⟨((hi i).1 _ (hs hy)).2,subset_iUnion (fun j ↦ I j y) i⟩
  · intro i
    unfold DefProduct
    have hb := (first (D.C.m+1) 1).mem (Nat.succ_pos _) (Nat.succ_pos _) hO.2.1
    have h : Test D.C.S (fun z ↦ z ∈ Cap.pair '' {p : Point (D.C.m+1) × ℝ |
        p.1 ∈ O' ∧ p.2 ∈ I i p.1}) := (hi i).2
    apply iff_test (h.conj hb)
    intro z
    constructor
    · rintro ⟨⟨p,⟨_,hp⟩,rfl⟩,hz⟩
      rw [Cap.pair,fstCoord_concat] at hz
      exact ⟨p,⟨hz,hp⟩,rfl⟩
    · rintro ⟨p,⟨hp,hp'⟩,rfl⟩
      refine ⟨⟨p,⟨hs hp,hp'⟩,rfl⟩,?_⟩
      rw [Cap.pair,fstCoord_concat]
      exact hp
  · intro J hJ hconv hn
    exact ha J hconv (fun _ h ↦ ⟨(hJ h).1.1,hs (hJ h).1.2⟩) hn (fun _ h ↦ (hJ h).2)

#print axioms component_trace

/-- Proposition 6.8 (prop:return), before eq:return-covered. The
placement restricted to the smaller base and the *closed* annulus
retains its graph and its polar range. -/
theorem placement_trace (hm : 1 ≤ C.m) {W W' : Set (Point C.m)}
    {ζ : Point C.m × ℝ → Point (C.m + 1)}
    (hw : W ∈ C.baseFamily) (hs : W ⊆ W')
    (hd : Cap.DefGraph C.S (W' ×ˢ Ioo 0 2) ζ)
    (hζ : MapsTo ζ (W' ×ˢ Ioo 0 2) C.polarDomain) :
    MapsTo ζ (W ×ˢ 𝔸) C.polarDomain ∧ Cap.DefGraph C.S (W ×ˢ 𝔸) ζ := by
  have hb : W ×ˢ 𝔸 ⊆ W' ×ˢ Ioo (0 : ℝ) 2 :=
    Set.prod_mono hs (Icc_subset_Ioo (by norm_num) (by norm_num))
  refine ⟨hζ.mono_left hb,graph_iff.mpr (C.S.defMap_subset (Nat.succ_pos _) (Nat.succ_pos _)
    (graph_iff.mp hd) ?_ (image_mono hb))⟩
  apply iff_test (((first C.m 1).mem (Nat.succ_pos _) hm hw.2.1).conj
    ((second C.m 1 0).inSet C.S (convex_Icc (1/2) (1 : ℝ))))
  intro x
  constructor
  · exact fun hx ↦ ⟨readPair x,⟨hx.1,hx.2⟩,pair_read x⟩
  · rintro ⟨⟨y,R⟩,⟨hy,hr⟩,rfl⟩
    rw [Cap.pair,fstCoord_concat,last_concat]
    exact ⟨hy,hr⟩

#print axioms placement_trace

end DefinableGradient.Polar.Exclusion
