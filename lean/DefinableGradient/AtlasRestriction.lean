module

public import DefinableGradient.AtlasGraph
public import DefinableGradient.BandCellsOriginal

/-! # Restriction to the small open polar cylinder -/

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

local notation "P₀" => (Subtype.mk (κ + 1) (Nat.succ_pos _) : ℕ+)
local notation "M₀" => (Subtype.mk (μ) (Nat.succ_pos _) : ℕ+)
local notation "B₀" => (Point (κ + 1) × Point μ)
local notation "X₀" => (Point (κ + 1) × Point μ × ℝ)

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-restricted-range). Encode just the
cap parameter as one Euclidean vector for 3.24. -/
def unpacked (x : X₀) : AtlasInput D := (readPair x.1,x.2)

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-restricted-range). The set 𝔓. -/
def restricted : Set X₀ :=
  {z | unpacked D z ∈ D.attained ∧ z.2.1 ∈ smallDomain D.C}

/-- Lemma 5.4 (lem:cap-atlas). Reversal of the encoding used for 3.24. -/
theorem at_external (x : X₀) : read D (external x) = unpacked D x := by
  simp only [read,unpacked,external,fstCoord_concat,last_concat,read_pair]

/-- Lemma 5.4 (lem:cap-atlas). The restricted joint range is definable. -/
theorem restricted_def : D.C.S.DefSet (external '' restricted D) := by
  have hy : Tuple (fun v ↦ (read D v).2.1) := fun i ↦ second (κ+1) (μ+1) (i.castAdd 1)
  have ht : Test D.C.S (fun v ↦ read D v ∈ D.attained) := attained_def D
  apply iff_test (ht.conj (hy.mem (Nat.add_pos_left (Nat.succ_pos _) _) (Nat.succ_pos _)
    (small D.C).1.2.1))
  intro v
  constructor
  · rintro ⟨hz,hy⟩
    refine ⟨(Cap.pair (read D v).1,(read D v).2),?_,input_read D v⟩
    simp only [restricted,mem_ofPred_eq,unpacked,read_pair]
    exact ⟨hz,hy⟩
  · rintro ⟨x,hx,rfl⟩
    rw [at_external]
    exact hx

/-- Lemma 5.4 (lem:cap-atlas). The same minimizing triple restricted
to 𝔓, in the required block order. -/
theorem restricted_graph :
    D.C.S.DefSet ((fun z ↦ concatenate (external z)
      (triple (selector D (unpacked D z)))) '' restricted D) := by
  have h := (graph_iff D _).mp (selector_def D)
  have hs : external '' restricted D ⊆ {v | read D v ∈ D.attained} := by
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_ofPred_eq,at_external]
    exact hx.1
  have hg := D.C.S.defMap_subset (Nat.add_pos_left (Nat.succ_pos _) _)
    (Nat.add_pos_left D.C.k.pos _) h (restricted_def D) hs
  unfold OMinimal.DefMap at hg
  rw [image_image] at hg
  simpa only [Function.comp_apply,at_external] using hg

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-restricted-range). Each fiber
is the full attained energy range, bounded by the range of f on D. -/
theorem restricted_range {t : Point (κ + 1)} (ht : readPair t ∈ D.parameters)
    {y : Point μ} (hy : y ∈ smallDomain D.C) :
    {E | (t,y,E) ∈ restricted D} = D.energies (D.capAt (readPair t)) y ∧
    Bornology.IsBounded {E | (t,y,E) ∈ restricted D} := by
  constructor
  · ext E
    exact ⟨fun h ↦ h.1.2.2,fun h ↦ ⟨⟨ht,(small D.C).1.1 hy,h⟩,hy⟩⟩
  · refine (Comparison.potential D.C D.L).2.subset ?_
    intro E he
    obtain ⟨u,hu,hr⟩ := he.1.2.2
    exact ⟨(y,u),hu.2.1,hr⟩

/-- Lemma 5.4 (lem:cap-atlas). The initial block of the restricted
triple is the bounded angular selector. -/
theorem angular_bound :
    Bornology.IsBounded ((fun z ↦ (selector D (unpacked D z)).1) '' restricted D) := by
  refine (unit_data D.C).2.1.isBounded.subset ?_
  rintro _ ⟨x,hx,rfl⟩
  exact (in_cap D hx.1).1

#print axioms unpacked
#print axioms restricted
#print axioms at_external
#print axioms restricted_def
#print axioms restricted_graph
#print axioms restricted_range
#print axioms angular_bound

end DefinableGradient.Bands.Atlas
