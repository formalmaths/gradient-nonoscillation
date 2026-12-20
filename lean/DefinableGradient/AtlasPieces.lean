module

public import DefinableGradient.AtlasFamily
public import DefinableGradient.EnergyBandsOriginal

/-! # The joint regions and signed increments -/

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

open Levels.BandCells
variable {W : Set (Point (D.C.k.val + 1) × Point (D.C.m + 1))}
  {t : Point (D.C.k.val + 1)}
  {F : Set (Set (Point (D.C.k.val + 1) × Point (D.C.m + 1)))} {A : Lists D}

/-- Lemma 5.4 (lem:cap-atlas). Projection of the ordered input onto
the cap and base variables of the table. -/
def location (x : Point ρ) : B₀ :=
  (fstCoord (κ+1) (μ+1) x,(read D x).2.1)

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-cells-domain). One joint piece 𝔇. -/
def region (W : Set B₀) (A : Lists D) (i : Fin A.j) : Set (Point ρ) :=
  {x | location D x ∈ W ∧ (read D x).2.2 ∈
    Ioo (A.α (location D x) i) (A.β (location D x) i)}

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-increment). The signed angular
increment on this joint piece. -/
def increment (A : Lists D) (i : Fin A.j) (x : Point ρ) :=
  ⟪A.ε i, (selector D (read D x)).1 - A.low (location D x) i⟫

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-span). The signed span is
constant along the energy variable. -/
def span (A : Lists D) (i : Fin A.j) (x : Point ρ) :=
  ⟪A.ε i, A.high (location D x) i - A.low (location D x) i⟫

/-- Lemma 5.4 (lem:cap-atlas). The fixed-parameter interval description
and the joint description agree. -/
theorem section_iff (h : Listed D W A) (i : Fin A.j) (x : Point ρ) :
    x ∈ region D W A i ↔ (read D x).2 ∈ strip D W A i (location D x).1 :=
  ⟨fun hx ↦ ⟨⟨(h.1 hx.1).2,hx.1⟩,hx.2⟩,fun hx ↦ ⟨hx.1.2,hx.2⟩⟩

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-intervals). All points of a
section of a band give attained energies. -/
theorem strip_mem (h : Listed D W A) (i : Fin A.j)
    {z : Point μ × ℝ} (hz : z ∈ strip D W A i t) :
    (readPair t, z) ∈ D.attained := by
  have ht := (h.1 hz.1.2).1
  have hp := (h.2.2.2.2.2.2.2.2 t ht).2.2.2.2.2.2.1 z.1 hz.1
  refine ⟨ht,(small D.C).1.1 hz.1.1,?_⟩
  rw [hp.2.2.2.2]
  exact Or.inl (mem_iUnion.mpr ⟨i,hz.2⟩)

/-- Lemma 5.4 (lem:cap-atlas). Every joint piece lies in 𝔓. -/
theorem region_sub (h : Listed D W A) (i : Fin A.j) :
    region D W A i ⊆ {x | read D x ∈ D.attained} :=
  fun x hx ↦ strip_mem D h i ((section_iff D h i x).mp hx)

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-ordered-bands). An energy lies
in at most one of the open intervals at a fixed base. -/
theorem index_unique (h : Listed D W A) {i j : Fin A.j} {x : Point ρ}
    (hi : x ∈ region D W A i) (hj : x ∈ region D W A j) : i = j := by
  have hv := (section_iff D h i x).mp hi
  have hs := h.2.2.2.2.2.2.2.2 (location D x).1 (h.1 hi.1).1
  have hp := (hs.2.2.2.2.2.2.1 _ hv.1).2.1
  rcases lt_trichotomy i j with hlt|he|hgt
  · exact (hj.2.1.not_ge (hi.2.2.le.trans (hp _ _ hlt))).elim
  · exact he
  · exact (hi.2.1.not_ge (hj.2.2.le.trans (hp _ _ hgt))).elim

#print axioms location
#print axioms region
#print axioms increment
#print axioms span
#print axioms section_iff
#print axioms strip_mem
#print axioms region_sub
#print axioms index_unique

end DefinableGradient.Bands.Atlas
