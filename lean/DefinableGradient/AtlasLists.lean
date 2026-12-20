module

public import DefinableGradient.AtlasRestriction

/-! # Energy arrays and parameter sections for the cap atlas -/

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
variable {W : Set B₀} {t : Point (κ + 1)}

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-intervals through eq:cap-cells-ends).
Group the arrays indexed by a single W in the finite family of 3.24. -/
structure Lists where
  j : ℕ
  l : ℕ
  ε : Fin j → Point κ
  α : B₀ → Point j
  β : B₀ → Point j
  g : B₀ → Point l
  low : B₀ → Fin j → Point κ
  high : B₀ → Fin j → Point κ

/-- Lemma 5.4 (lem:cap-atlas). The section Wν in Euclidean coordinates. -/
def base (W : Set B₀) (t : Point (κ + 1)) : Set (Point μ) :=
  slice (p := P₀) (m := M₀) (smallDomain D.C) W t

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-cells-domain). Open energy
interval over a base in the given parameter section. -/
def strip (W : Set B₀) (A : Lists D) (i : Fin A.j) (t : Point (κ + 1)) :=
  {z : Point μ × ℝ | z.1 ∈ base D W t ∧ z.2 ∈ Ioo (A.α (t, z.1) i) (A.β (t, z.1) i)}

/-- Lemma 5.4 (lem:cap-atlas). The clauses of Lemma 3.24 used on
each section, with the initial k coordinates decoded as angular data. -/
def Section (W : Set B₀) (A : Lists D) (t : Point (κ + 1)) : Prop :=
  let V := base D W t
  IsOpen V ∧ ContDiffOn ℝ 2 (fun y ↦ A.α (t, y)) V ∧
    ContDiffOn ℝ 2 (fun y ↦ A.β (t, y)) V ∧ ContDiffOn ℝ 2 (fun y ↦ A.g (t, y)) V ∧
    ContDiffOn ℝ 2 (fun y ↦ A.low (t, y)) V ∧ ContDiffOn ℝ 2 (fun y ↦ A.high (t, y)) V ∧
    (∀ y ∈ V, Pieces (D.energies (D.capAt (readPair t)) y)
      (A.α (t, y)).ofLp (A.β (t, y)).ofLp (A.g (t, y)).ofLp) ∧
    ∀ i : Fin A.j, let B := strip D W A i t
      IsOpen B ∧ D.C.S.DefSet (Cap.pair '' B) ∧
      ContDiffOn ℝ 2 (fun z ↦ selector D (readPair t, z)) B ∧
      ∀ y ∈ V, let σ := fun E ↦ (selector D (readPair t, y, E)).1
        (∀ E ∈ Ioo (A.α (t, y) i) (A.β (t, y) i),
          ⟪A.ε i, deriv σ E⟫ = ∑ j, |deriv (fun x ↦ σ x j) E|) ∧
        Tendsto (fun x ↦ ‖σ x - A.low (t, y) i‖) (𝓝[>] (A.α (t, y) i)) (𝓝 0) ∧
        Tendsto (fun x ↦ ‖σ x - A.high (t, y) i‖) (𝓝[<] (A.β (t, y) i)) (𝓝 0)

/-- Lemma 5.4 (lem:cap-atlas). The joint graph convention of 3.24. -/
def arrayGraph {n : ℕ} (W : Set B₀) (a : B₀ → Point n) :=
  D.C.S.DefSet ((fun z ↦ concatenate (joint z) (a z)) '' W)

/-- Lemma 5.4 (lem:cap-atlas). All graph and section conditions for
one W, proved simultaneously from the parameterized decomposition. -/
def Listed (W : Set B₀) (A : Lists D) : Prop :=
  W ⊆ {t | readPair t ∈ D.parameters} ×ˢ smallDomain D.C ∧
    D.C.S.DefSet (joint '' W) ∧ (∀ i j, IsSign (A.ε i j)) ∧
    arrayGraph D W A.α ∧ arrayGraph D W A.β ∧ arrayGraph D W A.g ∧
    arrayGraph D W (fun z ↦ flatten (fun i ↦ (A.low z i).ofLp)) ∧
    arrayGraph D W (fun z ↦ flatten (fun i ↦ (A.high z i).ofLp)) ∧
    ∀ t, readPair t ∈ D.parameters → Section D W A t

#print axioms Lists
#print axioms base
#print axioms strip
#print axioms Section
#print axioms arrayGraph
#print axioms Listed

end DefinableGradient.Bands.Atlas
