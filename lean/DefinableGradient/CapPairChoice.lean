module

public import DefinableGradient.CapPairDifference
public import DefinableGradient.CapEndLimit
public import DefinableGradient.CoverSectionChoice

/-! # Choice on the interior of the exceptional set -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Control
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Levels.Choice WithLp
variable (B : Sections)
local notation "μ" => B.C.m + 1
local notation "κ" => B.C.k.val
local notation "ℓ" => (Subtype.mk μ (Nat.succ_pos _) : ℕ+)
local notation "κ₂" => (Subtype.mk (κ + κ) (Nat.add_pos_left B.C.k.pos _) : ℕ+)

open Cap.Endpoint

/-- Lemma 5.8 (lem:cap-controls, eq:cap-exceptional). Definability with the quantifiers
in the order for every τ, there exists a pair. -/
theorem exceptional_def : B.C.S.DefSet (exceptional B) := by
  have ho : Test B.C.S (fun i ↦ i ∈ B.O) := ((polar_tests_original B.C).1.members _ B.base.1).2
  apply Test.conj ho
  apply all_reals (Nat.succ_pos _)
  apply both ((second μ 1 0).inSet B.C.S (convex_Ioo 0 1))
  apply exists_point (Nat.succ_pos _) (Nat.add_pos_left B.C.k.pos κ)
  exact strict_test B (Nat.add_pos_right _ (Nat.add_pos_left B.C.k.pos κ))
    ((first μ 1).lift _) (second _ _)
    ((second μ 1 0).lift _)

/-- Lemma 5.8 (lem:cap-controls, eq:cap-pair-choice). Choose simultaneously over the
interior of the exceptional set and the open parameter interval. -/
theorem choose_pair :
    ∃ ϑ : Point (μ + 1) → Point (κ + κ),
      B.C.S.DefMap (tube (j := ℓ) (interior (exceptional B)) 1) ϑ ∧
      ∀ y ∈ interior (exceptional B), ∀ t ∈ Ioo (0 : ℝ) 1,
        let x := ϑ (concatenate y (singletonCoord t))
        pairs B y x ∧ mass B y x < t * ‖delta B y x‖ := by
  let X := interior (exceptional B)
  let D := tube (j := ℓ) X 1
  let P := fun u : Point (μ + 1) ↦ {x | pairs B (fstCoord μ 1 u) x ∧
    mass B (fstCoord μ 1 u) x < last μ 1 u 0 * ‖delta B (fstCoord μ 1 u) x‖}
  have hd : B.C.S.DefSet D :=
    ((first μ 1).mem (Nat.succ_pos _) (Nat.succ_pos _)
      (B.C.S.interior_def (exceptional_def B))).conj
      ((second μ 1 0).inSet B.C.S (convex_Ioo 0 1))
  have hp : Cover.Fibers B.C.S P :=
    strict_test B (Nat.add_pos_right _ (Nat.add_pos_left B.C.k.pos κ))
    ((first μ 1).lift _) (second _ _) ((second μ 1 0).lift _)
  obtain ⟨ϑ,hϑ,hh⟩ := hp.choice (Nat.succ_pos _) (Nat.add_pos_left B.C.k.pos κ) hd
    (fun _ hu ↦ (interior_subset hu.1).2 _ hu.2)
  refine ⟨ϑ,hϑ,fun y hy t ht ↦ ?_⟩
  have h := hh (concatenate y (singletonCoord t)) ((over (j := ℓ)).mpr ⟨hy,ht⟩)
  simp only [P,mem_ofPred_eq,fstCoord_concat,last_concat] at h
  exact h

/-- Lemma 5.8 (lem:cap-controls). Both components are unit vectors,
so all possible choices are bounded. -/
theorem pairs_norm {y x} (h : pairs B y x) : ‖x‖^2 = 2 := by
  have e := Fourth.norm_cat (unpack κ κ x).1 (unpack κ κ x).2
  have hz : ‖(unpack κ κ x).1‖ = 1 := h.1.2
  have hw : ‖(unpack κ κ x).2‖ = 1 := h.2.1.2
  rw [cat_unpack,hz,hw] at e
  norm_num at e
  exact e

#print axioms exceptional_def
#print axioms choose_pair
#print axioms pairs_norm

end DefinableGradient.Bands.Control
