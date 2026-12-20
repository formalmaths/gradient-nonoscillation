module

public import DefinableGradient.AtlasArrays

/-! # Definability of the increment and span -/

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

/-- Lemma 5.4 (lem:cap-atlas). Project one endpoint vector out of
the flattened C² array of 3.24 on any section or joint domain. -/
theorem endpoint_row {n j : ℕ} {V : Set (Point n)} (hn : 0 < n)
    (hd : D.C.S.DefSet V) {f : Point n → Fin j → Point κ}
    (hf : D.C.S.DefMap V (fun x ↦ flatten (fun i ↦ (f x i).ofLp))) (i : Fin j) :
    D.C.S.DefMap V (fun x ↦ f x i) := by
  apply array_def hn hd
  intro k
  have h := RankAux.coord_def hn (Nat.mul_pos (Nat.zero_lt_of_lt i.isLt) D.C.k.pos)
    hf (finProdFinEquiv (i,k))
  simpa only [flatten,ofLp_toLp,Equiv.symm_apply_apply] using h

/-- Lemma 5.4 (lem:cap-atlas). Definability of both endpoint rows
on the joint open interval. -/
theorem region_row (h : Listed D W A) (i : Fin A.j) {a : B₀ → Fin A.j → Point κ}
    (ha : arrayGraph D W (fun z ↦ flatten (fun j ↦ (a z j).ofLp))) :
    D.C.S.DefMap (region D W A i) (fun x ↦ a (location D x) i) := by
  have hr : 0 < ρ := Nat.add_pos_left (Nat.succ_pos _) _
  have hm := array_over D hr ha (location_terms D)
  have hn := Nat.mul_pos (Nat.zero_lt_of_lt i.isLt) D.C.k.pos
  have hd := region_def D h i
  exact endpoint_row D hr hd (f := fun x ↦ a (location D x))
    (D.C.S.defMap_subset hr hn hm hd (fun _ hx ↦ hx.1)) i

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-increment and eq:cap-span).
Both signed expressions are definable on the entire joint piece. -/
theorem signed_def (h : Listed D W A) (i : Fin A.j) :
    D.C.S.DefScalar (region D W A i) (increment D A i) ∧
    D.C.S.DefScalar (region D W A i) (span D A i) := by
  have hr : 0 < ρ := Nat.add_pos_left (Nat.succ_pos _) _
  have hn : 0 < δ := Nat.add_pos_left D.C.k.pos _
  have hd := region_def D h i
  have hf := D.C.S.defMap_subset hr hn ((graph_iff D _).mp (selector_def D))
    hd (region_sub D h i)
  have hs : D.C.S.DefMap (region D W A i) (fun x ↦ (selector D (read D x)).1) := by
    apply array_def hr hd
    intro j
    have hc := RankAux.coord_def hr hn hf (j.castAdd (μ+κ))
    simpa only [Function.comp_apply,triple,concatenate,ofLp_toLp,Fin.append_left] using hc
  have hl := region_row D h i (a := A.low) h.2.2.2.2.2.2.1
  have hu := region_row D h i (a := A.high) h.2.2.2.2.2.2.2.1
  exact ⟨EnergyBands.signed_def hr D.C.k.pos hs hl _,EnergyBands.signed_def hr D.C.k.pos hu hl _⟩

#print axioms endpoint_row
#print axioms region_row
#print axioms signed_def

end DefinableGradient.Bands.Atlas
