module

public import DefinableGradient.AtlasUnion

/-! # Read the joint bands on individual cap sections -/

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

open Levels.EnergyBands

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-cells-domain). Reading a
point of the slice in the joint coordinates. -/
theorem slice_location (t : Point (κ + 1)) (z : Point μ × ℝ) :
    location D (external (t, z)) = (t, z.1) ∧
    read D (external (t, z)) = (readPair t, z) := by
  rw [location,at_external,unpacked,external,fstCoord_concat]
  exact ⟨rfl,rfl⟩

/-- Lemma 5.4 (lem:cap-atlas). The active section of one region
is exactly its open strip. -/
theorem section_region (h : Listed D W A) (i : Fin A.j) (t : Point (κ + 1))
    (z : Point μ × ℝ) : external (t, z) ∈ region D W A i ↔ z ∈ strip D W A i t := by
  rw [section_iff D h,(slice_location D t z).1,(slice_location D t z).2]

/-- Lemma 5.4 (lem:cap-atlas). Restrict any of the joint array graphs
to the fixed parameter t on its designated open base. -/
theorem section_array {n : ℕ} {f : B₀ → Point n} (h : Listed D W A)
    (hd : arrayGraph D W f) (t : Point (κ + 1)) :
    D.C.S.DefMap (base D W t) (fun y ↦ f (t, y)) := by
  let p := fun y : Point μ ↦ (t, y)
  have hc : Tuple (fun _ : Point μ ↦ t) := fun _ ↦ Formula.const _
  have hp : Tuple (joint ∘ p) := hc.cat (identity _)
  have he : base D W t = p ⁻¹' W := by
    ext y
    exact ⟨fun hy ↦ hy.2,fun hy ↦ ⟨(h.1 hy).2,hy⟩⟩
  rw [he]
  exact array_over D (Nat.succ_pos _) hd hp

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-cells-smooth). Read the selected
triple as the level profile of 3.22 for use in the differential. -/
theorem profile_strip (h : Listed D W A) (ht : readPair t ∈ D.parameters) (i : Fin A.j) :
    let C := DiskWork.selected (cap_level D ht)
    let B := strip D W A i t
    B ⊆ C.E ∧ IsOpen B ∧ D.C.S.DefSet (Cap.pair '' B) ∧ ContDiffOn ℝ 2 C.f B := by
  obtain ⟨ho,hd,hf,_⟩ := (h.2.2.2.2.2.2.2.2 t ht).2.2.2.2.2.2.2 i
  exact ⟨fun _ hz ↦ (energy_iff D ht).mpr (strip_mem D h i hz),ho,hd,
    hf.congr (fun z _ ↦ (selector_eq D ht z).symm)⟩

#print axioms slice_location
#print axioms section_region
#print axioms section_array
#print axioms profile_strip

end DefinableGradient.Bands.Atlas
