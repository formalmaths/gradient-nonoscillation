module

public import DefinableGradient.ReturnExclusionHessData

/-! # Positive indexing of the boundary sections -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

namespace Hess
/-- Proposition 6.8 (prop:return, following eq:return-boundaries).
Enumerate the finite set of sections by positive integers less than
one plus its cardinality, including the empty enumeration. -/
theorem enumerate {m : ℕ} {H : Set (Point m → ℝ)} (hf : H.Finite) :
    ∃ (I : Set ℕ+) (α : ℕ+ → Point m → ℝ),
      I = {i : ℕ+ | i.val < 1 + H.ncard} ∧ I.Finite ∧ BijOn α I H := by
  classical
  let : Fintype H := hf.fintype
  let n := Fintype.card H
  let e := (Fintype.equivFin H).symm
  let I := {i : ℕ+ | i.val < 1 + n}
  let p : Fin n → ℕ+ := fun i ↦ ⟨i.val + 1, Nat.succ_pos _⟩
  have hp : BijOn p univ I := by
    refine ⟨fun i _ ↦ ?_, ?_, ?_⟩
    · change i.val + 1 < 1 + n
      omega
    · intro i _ j _ h
      have h' : i.val + 1 = j.val + 1 := congrArg PNat.val h
      exact Fin.ext (Nat.add_right_cancel h')
    · intro i hi
      change i.val < 1 + n at hi
      have h := i.pos
      refine ⟨⟨i.val - 1, by omega⟩, mem_univ _, ?_⟩
      apply Subtype.ext
      change i.val - 1 + 1 = i.val
      omega
  let α := fun i : ℕ+ ↦ if h : i.val - 1 < n then (e ⟨i.val - 1, h⟩).val else 0
  have he : BijOn (α ∘ p) univ H := by
    have h : α ∘ p = fun i ↦ (e i).val := by
      funext i
      change (if h : i.val < n then (e ⟨i.val, h⟩).val else 0) = (e i).val
      exact dite_eq_left i.isLt
    rw [h]
    refine ⟨fun i _ ↦ (e i).property, fun i _ j _ hij ↦
      e.injective (Subtype.ext hij), fun x hx ↦ ?_⟩
    exact ⟨e.symm ⟨x, hx⟩, mem_univ _, by simp⟩
  refine ⟨I, α, ?_, hp.image_eq ▸ (finite_univ.image p), ?_⟩
  · simp only [I, n, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := hp.surjOn hi
    exact he.mapsTo hj
  · intro i hi j hj hij
    obtain ⟨k, hk, rfl⟩ := hp.surjOn hi
    obtain ⟨l, hl, rfl⟩ := hp.surjOn hj
    exact congrArg p (he.injOn hk hl hij)
  · intro x hx
    obtain ⟨i, hi, h⟩ := he.surjOn hx
    exact ⟨p i, hp.mapsTo hi, h⟩

#print axioms enumerate

end Hess

end DefinableGradient.Polar.Exclusion
