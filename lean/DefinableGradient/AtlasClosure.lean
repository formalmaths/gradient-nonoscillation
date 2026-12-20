module

public import DefinableGradient.AtlasRange

/-! # Definability of the cap level closures -/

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

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-level). The graph of the family of
closures. A point in the last block encodes the entire triple. -/
def feasible : Set (Point (ρ+δ)) :=
  {x | let z := read D (fstCoord ρ δ x)
       z ∈ D.attained ∧ coordinates μ κ (Formula.last ρ δ x) ∈ D.level z.1 z.2.1 z.2.2}

/-- Lemma 5.4 (lem:cap-atlas). In a fixed fiber only the inequality
against the cap center has to be added to the sphere test. -/
theorem cap_test (hν : ν ∈ D.parameters) (y : Point μ) (u : Point κ) :
    (y,u) ∈ (cap_level D hν).DK ↔
      (y,u) ∈ (ambient D).DK ∧ ‖u - ν.1‖^2 ≤ ν.2^2 := by
  rw [sq_le_sq₀ (norm_nonneg _) hν.2.1.le]
  exact ⟨fun h ↦ ⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩,
    fun h ↦ ⟨h.1.1,h.1.2.1,h.1.2.2,h.2⟩⟩

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-selected). The fixed-level closure
test from 3.21 with the parameter retained in all distance quantifiers. -/
theorem feasible_def : D.C.S.DefSet (feasible D) := by
  let n := ρ + δ
  let z := fun x ↦ read D (fstCoord ρ δ x)
  let w := fun x ↦ (z x).1.1
  let b := fun x ↦ (z x).1.2
  let y := fun x ↦ (z x).2.1
  let t := fun x ↦ (z x).2.2
  let p := Formula.last ρ δ
  have hw : Tuple w := ((first κ 1).lift (μ+1)).lift δ
  have hb : Term b := ((second κ 1 0).lift (μ+1)).lift δ
  have hy : Tuple y := fun i ↦ (second (κ+1) (μ+1) (i.castAdd 1)).lift δ
  have ht : Term t := (second (κ+1) (μ+1) ((0 : Fin 1).natAdd μ)).lift δ
  have hp : Tuple p := second _ _
  have hr : 0 < ρ := Nat.add_pos_left (Nat.succ_pos _) _
  have hn : 0 < n := Nat.add_pos_left hr _
  have hl : 0 < δ := Nat.add_pos_left D.C.k.pos _
  have h : Test D.C.S (fun x ↦ ∀ η > (0 : ℝ), ∃ u : Point κ, ∃ v : Point δ,
      ((((y x,u) ∈ (ambient D).DK ∧ D.L.f (y x,u) = t x) ∧
        coordinates μ κ v = (ambient D).data (y x,u)) ∧ ‖u - w x‖^2 ≤ (b x)^2) ∧
        ‖p x - v‖ ^ 2 < η ^ 2) := by
    apply all_reals hn
    apply Formula.both ((Formula.const 0).lt (second n 1 0) D.C.S)
    apply exists_point (Nat.succ_pos _) D.C.k.pos
    apply exists_point (Nat.add_pos_left (Nat.succ_pos _) _) hl
    have hu := (second (n+1) κ).lift δ
    exact ((data_test (ambient D) (Nat.add_pos_right _ hl) (((hy.lift 1).lift κ).lift δ)
      hu (second _ _) (((ht.lift 1).lift κ).lift δ)).conj
      ((hu.sub (((hw.lift 1).lift κ).lift δ)).sq.le
        (((hb.lift 1).lift κ).lift δ).sq D.C.S)).conj
      ((((((hp.lift 1).lift κ).lift δ).sub (second _ _)).sq).lt
        (((second n 1 0).lift κ).lift δ).sq D.C.S)
  apply iff_test (((first ρ δ).mem hn hr (attained_def D)).conj h)
  intro x
  change (z x ∈ D.attained ∧ _) ↔ z x ∈ D.attained ∧
    coordinates μ κ (p x) ∈ D.level (z x).1 (y x) (t x)
  apply and_congr_right
  intro hz
  have he := (energy_iff D hz.1).mpr hz
  rw [← fiber_eq D hz.1 (z x).2]
  refine Iff.trans ?_ (closure_iff (cap_level D hz.1) he (p x)).symm
  apply forall_congr'
  intro η
  apply forall_congr'
  intro _
  apply exists_congr
  intro u
  apply exists_congr
  intro v
  have hcap := cap_test D hz.1 (y x) u
  exact ⟨fun h ↦ ⟨⟨⟨hcap.mpr ⟨h.1.1.1.1,h.1.2⟩,h.1.1.1.2⟩,h.1.1.2⟩,h.2⟩,
    fun h ↦ ⟨⟨⟨⟨(hcap.mp h.1.1.1).1,h.1.1.2⟩,h.1.2⟩,(hcap.mp h.1.1.1).2⟩,h.2⟩⟩

#print axioms feasible
#print axioms cap_test
#print axioms feasible_def

end DefinableGradient.Bands.Atlas
