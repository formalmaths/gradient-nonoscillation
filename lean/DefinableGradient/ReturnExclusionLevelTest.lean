module

public import DefinableGradient.ReturnExclusionRowFamily

/-! # The joint inverse-label and absolute row fiber -/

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

/-- Proposition 6.8 (prop:return, eq:return-level-count). The joint
fiber of the inverse label and the absolute row value, before
discarding critical points. -/
theorem level_test (hS : AtlasGraph D (singletonCoord ∘ S)) (hn : 0 < n)
    (hw : Tuple w) (hb : Term b) (hh : Term h) (hx : Tuple x)
    (hz : Tuple z) (hv : Term v) (he : Term E)
    (hs : Term s) (ha : Term a) :
    Test D.C.S (fun t ↦ (w t, b t) ∈ D.parameters ∧ 0 < h t ∧ x t ∈ D.C.U ∧
      (v t, E t) ∈ rowDomain D S (w t, b t) (h t) (x t) ∧
      S ((w t, b t), Lift.pair (x t) (v t * h t), E t) = s t ∧
      |rowValue D S (w t, b t) (h t) (x t) (z t) (v t, E t)| = a t) := by
  have hy : Tuple (fun t ↦ Lift.pair (x t) (v t * h t)) := hx.cat (hv.mul hh).single
  have ht := radial_label_test D hS hn hw hb hy he hs
  have hr : Test D.C.S (fun t ↦ ∃ r : ℝ, ((w t, b t) ∈ D.parameters ∧
      0 < h t ∧ x t ∈ D.C.U ∧ (v t, E t) ∈ rowDomain D S (w t, b t) (h t) (x t) ∧
      rowValue D S (w t, b t) (h t) (x t) (z t) (v t, E t) = r) ∧
      0 ≤ a t ∧ r ^ 2 = a t ^ 2) := by
    apply exists_real hn
    apply (row_test D hS (Nat.succ_pos _) (hw.lift 1) (hb.lift 1) (hh.lift 1) (hx.lift 1)
      (hz.lift 1) (hv.lift 1) (he.lift 1) (second n 1 0)).conj
    exact ((Formula.const 0).le (ha.lift 1) D.C.S).conj
      ((second n 1 0).sq.eq (ha.lift 1).sq D.C.S)
  apply iff_test (ht.conj hr)
  intro t
  constructor
  · rintro ⟨⟨_, hs'⟩, _, ⟨hc, hp, hx', hd, rfl⟩, ha', heq⟩
    exact ⟨hc, hp, hx', hd, hs', (sq_eq_sq₀ (abs_nonneg _) ha').mp ((sq_abs _).trans heq)⟩
  · rintro ⟨hc, hp, hx', hd, hs', heq⟩
    exact ⟨⟨(smoothDomain_data _ _).1 hd.2, hs'⟩, _,
      ⟨hc, hp, hx', hd, rfl⟩, heq ▸ abs_nonneg _, by rw [← heq, sq_abs]⟩

#print axioms level_test

end DefinableGradient.Polar.Exclusion
