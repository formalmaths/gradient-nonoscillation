module

public import DefinableGradient.CapPassMass

/-! # Contradiction at the extremal zero -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Passage
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar
variable (D : ComparisonData) {y : Point (D.C.m + 1)} {r a b c : ℝ}
local notation "μ" => D.C.m + 1
local notation "κ₀" => D.C.k.val
local notation "V₀" => D.vEnd r y
local notation "P₀" => D.pEnd r y
local notation "t₀" => D.L.a y
local notation "L₀" => toEuclideanLin (D.R y)
local notation "R₀" => jacobian (D.σEnd r) y
local notation "Δ₀" => D.diff (D.E r)
local notation "ε₀" => (1 - 2 * r / D.radius)

/-- Lemma 5.15 (nri:cap:end, it:cap-no-passage).
The decision at the original base holds over the whole interval.
At the extremal zero only the strict endpoint test remains. -/
theorem impossible (hr : r ∈ ({0,D.radius} : Set ℝ))
    (h : D.W ⊆ D.infEnd r ∨ D.W ⊆ D.zeroEnd r ∨ D.W ⊆ D.endTest r)
    (hab : a < b) (hi : Icc a b ⊆ D.J)
    (hs : ((r = 0 ∧ Δ₀ a ≤ 0 ∧ 0 < Δ₀ b) ∨ (r = D.radius ∧ Δ₀ a < 0 ∧ 0 ≤ Δ₀ b))) : False := by
  have hz := exclude_zero D hr hab hi hs
  have hd := (regular D hr).2.continuousOn.mono
    (show Icc a b ⊆ times D.C D.O from fun _ h' ↦ (location D (hi h')).1)
  obtain ⟨c,hc,he,_,γ,hg,hstep⟩ := extreme D hab hd hs
  have hpos := nonnegative D hr (hi hc) he hg hstep
  obtain ⟨_,hω,hE⟩ := location D (hi hc)
  have hf : D.C.ω c ∈ D.fiber (D.E r) (D.C.Q c) :=
    ⟨hω,hE.symm.trans (sub_eq_zero.mp he)⟩
  obtain ⟨hn,hm⟩ := finite_cost D hr hi hc he hg hstep
  have hw : D.C.Q c ∈ D.W := (hi hc).1.2
  have hN := (h.resolve_left (fun hu ↦ hn (hu hw))).resolve_left hz
  have hneg := (hN hw).2 _ hf hm
  rw [(rate D hr (hi hc)).1] at hpos
  exact hneg.not_ge (sub_nonneg.mp hpos)

#print axioms impossible

end DefinableGradient.Bands.Passage
