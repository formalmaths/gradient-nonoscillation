module

public import DefinableGradient.ReturnExclusionRowGraph
public import DefinableGradient.ReturnExclusionSmoothGradient

/-! # A first-order formula for all row values -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

open FrameCalc
variable (D : CapData) {S : AtlasInput D → ℝ}
local notation "ℓ" => (D.C.m + 1)
local notation "κ" => D.C.k.val
local notation "δ" => (κ + 1 + (ℓ + 1))
local notation "A₀" => Set.ofPred (fun z : AtlasInput D ↦ Prod.snd z ∈ smoothSlice D S (Prod.fst z))
local notation "Q₀" => (Atlas.input D '' A₀)
local notation "g₀" => (fun z : AtlasInput D ↦
  gradient (fun y ↦ S (Prod.fst z, y, Prod.snd (Prod.snd z))) (Prod.fst (Prod.snd z)))
local notation "R₀" => (fun z : AtlasInput D ↦
  toEuclideanLin (D.L.gbar (Prod.fst (Prod.snd z)))⁻¹ (g₀ z))
variable {n : ℕ} {w : Point n → Point D.C.k} {b h v E s a u : Point n → ℝ}
    {x : Point n → Point D.C.m} {y z : Point n → Point (D.C.m + 1)}

/-- Proposition 6.8 (prop:return, eq:return-row-graph).
Substitute the joint parameter and energy coordinates in the graph
of the raised vector, retaining only points of the smooth slice. -/
theorem raised_test (hS : AtlasGraph D (singletonCoord ∘ S)) (hn : 0 < n)
    (hw : Tuple w) (hb : Term b) (hy : Tuple y) (he : Term E) (hz : Tuple z) :
    Test D.C.S (fun t ↦ (y t, E t) ∈ smoothSlice D S (w t, b t) ∧
      z t = R₀ ((w t, b t), y t, E t)) := by
  have hg := raised_def D (smoothSlice_def D hS) (smoothSlice_gradient D hS)
  have h := graph hg hn (Nat.add_pos_left (Nat.succ_pos _) _)
    ((hw.cat hb.single).cat (hy.cat he.single)) hz
  apply iff_test h
  intro t
  let p : AtlasInput D := ((w t, b t), y t, E t)
  change (Atlas.input D p ∈ Q₀ ∧ z t = R₀ (Atlas.read D (Atlas.input D p))) ↔
    (p ∈ A₀ ∧ z t = R₀ p)
  have hi : Function.Injective (Atlas.input D) :=
    Function.LeftInverse.injective (Atlas.read_input D)
  rw [hi.mem_set_image, Atlas.read_input]

#print axioms raised_test

/-- Proposition 6.8 (prop:return, eq:return-row-graph).
The defining formula for the entire row graph with all components
of the row covector free. -/
theorem row_test (hS : AtlasGraph D (singletonCoord ∘ S)) (hn : 0 < n)
    (hw : Tuple w) (hb : Term b) (hh : Term h) (hx : Tuple x)
    (hz : Tuple z) (hv : Term v) (he : Term E) (hu : Term u) :
    Test D.C.S (fun t ↦ (w t, b t) ∈ D.parameters ∧ 0 < h t ∧ x t ∈ D.C.U ∧
      (v t, E t) ∈ rowDomain D S (w t, b t) (h t) (x t) ∧
      rowValue D S (w t, b t) (h t) (x t) (z t) (v t, E t) = u t) := by
  let Y := fun t ↦ Lift.pair (x t) (v t * h t)
  have hy : Tuple Y := hx.cat (hv.mul hh).single
  have hm := (families D.C D.L).choose
  have ht : Test D.C.S (fun t ↦ 0 < h t ∧ x t ∈ D.C.U ∧ 0 < v t ∧
      ∃ r : Point ℓ, ((Y t, E t) ∈ smoothSlice D S (w t, b t) ∧
        r = R₀ ((w t, b t), Y t, E t)) ∧
        -(v t * h t) * ⟪z t, toEuclideanLin (rowProject (Y t)) r⟫ = u t) := by
    apply ((Formula.const 0).lt hh D.C.S).conj
    apply (hx.mem hn hm D.C.base.2).conj
    apply ((Formula.const 0).lt hv D.C.S).conj
    apply exists_point hn (Nat.succ_pos _)
    have hr := second n ℓ
    apply (raised_test D hS (Nat.add_pos_left hn _) (hw.lift ℓ) (hb.lift ℓ) (hy.lift ℓ)
      (he.lift ℓ) hr).conj
    have hneg : Term (fun t ↦ -(v t * h t)) := by
      simpa only [zero_sub] using (Formula.const 0).sub (hv.mul hh)
    exact ((hneg.lift ℓ).mul (ProfileJet.inner_term (hz.lift ℓ)
      (projection_tuple (hy.lift ℓ) hr))).eq (hu.lift ℓ) D.C.S
  apply iff_test ht
  intro t
  constructor
  · rintro ⟨hh', hx', hv', _, ⟨h, rfl⟩, heq⟩
    have hν : ((w t, b t), Y t, E t) ∈ D.attained := (smoothDomain_data _ _).1 h
    exact ⟨hν.1, hh', hx', ⟨hv', h⟩, heq⟩
  · rintro ⟨_, hh', hx', ⟨hv', h⟩, heq⟩
    exact ⟨hh', hx', hv', _, ⟨h, rfl⟩, heq⟩

#print axioms row_test

end DefinableGradient.Polar.Exclusion
