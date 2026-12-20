module

public import DefinableGradient.ReturnExclusionControlFixed
public import DefinableGradient.QuadraticDifferentiate

/-! # The common array of observations with a zero first coordinate -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

/-- Proposition 6.8 (prop:return, before eq:return-control-cover).
Assemble the finite list of blocks of bounded definable C¹ functions.
Start with the single coordinate zero, so the empty family is included.
Each old coordinate appears as the same function on the full space. -/
theorem control_array {ι : Type} [Finite ι] {m : ℕ+} {S : OMinimal}
    {U : Set (Point m)} (hU : S.DefSet U)
    (n : ι → ℕ+) (φ : ∀ i, Point m → Point (n i))
    (hφ : ∀ i, Packet (m := m) (p := n i) S U (φ i)) :
    ∃ (q : ℕ+) (j : Point m → Point q),
      Packet (m := m) (p := q) S U j ∧ (∀ y, j y ⟨0, q.pos⟩ = 0) ∧
      ∀ i k, ∃ r, (fun y ↦ j y r) = (fun y ↦ φ i y k) := by
  classical
  have h (T : Finset ι) : ∃ (q : ℕ+) (j : Point m → Point q),
      Packet (m := m) (p := q) S U j ∧ (∀ y, j y ⟨0, q.pos⟩ = 0) ∧
      ∀ i ∈ T, ∀ k, ∃ r, (fun y ↦ j y r) = (fun y ↦ φ i y k) := by
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨1, fun _ ↦ 0, ⟨?_, contDiffOn_const, Barrier.zero_def (k := 1) hU⟩,
        fun _ ↦ rfl, by simp⟩
      refine isBounded_iff_forall_norm_le.mpr ⟨0, ?_⟩
      rintro _ ⟨_, _, rfl⟩
      exact norm_zero.le
    | @insert i T _ ih =>
      obtain ⟨q, j, hj, hz, he⟩ := ih
      obtain ⟨hb, hd, hc⟩ := Control.concat_data (S := S) (f := j) (g := φ i) (E := U) m.pos
        ⟨hj.1, hj.2.2, hj.2.1⟩ ⟨(hφ i).1, (hφ i).2.2, (hφ i).2.1⟩
      refine ⟨⟨_, Nat.add_pos_left q.pos (n i).val⟩, fun y ↦ concatenate (j y) (φ i y),
        ⟨hb, hc, hd⟩, ?_, ?_⟩
      · intro y
        exact (Fin.append_left (j y).ofLp (φ i y).ofLp ⟨0, q.pos⟩).trans (hz y)
      intro l hl k
      rcases Finset.mem_insert.mp hl with rfl|hl
      · exact ⟨k.natAdd q.val, funext fun y ↦ Fin.append_right (j y).ofLp (φ l y).ofLp k⟩
      · obtain ⟨r, hr⟩ := he l hl k
        exact ⟨r.castAdd (n i).val,
          (funext fun y ↦ Fin.append_left (j y).ofLp (φ i y).ofLp r).trans hr⟩
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨q, j, hj, hz, he⟩ := h Finset.univ
  exact ⟨q, j, hj, hz, fun i ↦ he i (Finset.mem_univ _)⟩

#print axioms control_array

end DefinableGradient.Polar.Exclusion
