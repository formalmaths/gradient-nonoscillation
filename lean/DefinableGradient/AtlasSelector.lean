module

public import DefinableGradient.AtlasObjective
public import DefinableGradient.VisitWorkChoice

/-! # The lexicographically minimizing triple for each cap -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Atlas
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar ExteriorOrder Levels Levels.Choice WithLp
variable (D : CapData) {ν : Point D.C.k × ℝ}

local notation "κ" => D.C.k.val
local notation "μ" => (D.C.m + 1)
local notation "ρ" => (κ + 1 + (μ + 1))
local notation "δ" => (κ + (μ + κ))

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-selected). Select the minimizing
profile of 3.21 at each cap. Only the attained set matters. -/
def selector (z : AtlasInput D) : AtlasTriple D := by
  classical
  exact if h : z.1 ∈ D.parameters then (DiskWork.selected (cap_level D h)).f z.2 else 0

/-- Lemma 5.4 (lem:cap-atlas). Identification with Setting 3.22 for
each parameter, valid also when differentiating in (y,E). -/
theorem selector_eq (hν : ν ∈ D.parameters) (z : Point μ × ℝ) :
    selector D (ν, z) = (DiskWork.selected (cap_level D hν)).f z := by
  unfold selector
  exact dite_eq_left hν

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-selected, eq:cap-lex).
Membership and lexicographic minimality for every attained energy. -/
theorem selected_lex {z : AtlasInput D} (hz : z ∈ D.attained) :
    selector D z ∈ D.level z.1 z.2.1 z.2.2 ∧ ∀ p ∈ D.level z.1 z.2.1 z.2.2,
      PairLe ((ambient D).F z.2.1 (selector D z)) (triple (selector D z))
        ((ambient D).F z.2.1 p) (triple p) := by
  let C := cap_level D hz.1
  have he : z.2 ∈ C.E := (energy_iff D hz.1).mpr hz
  have hf := (DiskWork.selected C).definitions.2.2.2.2.2.2
  obtain ⟨v,hv⟩ := (fixed_properties C he).1
  rw [← fiber_eq D hz.1 z.2,show selector D z = (DiskWork.selected C).f z.2 from
    selector_eq D hz.1 z.2]
  exact ⟨(hf z.2 he v hv).1,fun p hp ↦ (lex_iff _ _ _ _).mp (hf z.2 he p hp).2⟩

/-- Lemma 5.4 (lem:cap-atlas). The selected angular vector belongs
to its closed cap, including when the triple is only a limit. -/
theorem in_cap {z : AtlasInput D} (hz : z ∈ D.attained) :
    (selector D z).1 ∈ D.capAt z.1 := by
  have h := (selected_lex D hz).1
  rw [← fiber_eq D hz.1 z.2] at h
  exact (fixed_properties (cap_level D hz.1) ((energy_iff D hz.1).mpr hz)).2.1 _ h

/-- Lemma 5.4(i) (lem:cap-atlas, it:cap-selected). Forget the
tie-breaker only after proving the full comparison on the whole base. -/
theorem minimum {q d p} (ht : Transform D q d p) (hν : ν ∈ D.parameters)
    (y : Point μ) (hy : y ∈ D.C.polarDomain) (E : ℝ) (he : E ∈ D.energies (D.capAt ν) y)
    (x : AtlasTriple D) (hx : x ∈ D.level ν y E) :
    selector D (ν, y, E) ∈ D.level ν y E ∧ q y (selector D (ν, y, E)) ≤ q y x := by
  obtain ⟨hs,h⟩ := selected_lex D (z := (ν, y, E)) ⟨hν,hy,he⟩
  rw [(ht y hy _).2.1,(ht y hy _).2.1]
  exact ⟨hs,(h x hx).elim le_of_lt fun h' ↦ h'.1.le⟩

#print axioms selector
#print axioms selector_eq
#print axioms selected_lex
#print axioms in_cap
#print axioms minimum

end DefinableGradient.Bands.Atlas
