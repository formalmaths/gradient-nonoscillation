module

public import DefinableGradient.ReturnExclusionLiftPacket

/-! # The final domain and the closed annular region -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

open Lift.Annulus
variable (C : Excursions.Data) {a : Point C.m → ℝ}
    {Y : Set (Point (C.m + 1))} {W : Set (Point C.m)}
local notation "V₀" => Icc (3 / 5 : ℝ) (9 / 10)

/-- Proposition 6.8 (prop:return, following eq:return-connection).
O is the observation domain intersected with the positive cylinder
over the smaller base window. -/
theorem final_domain (hm : 0 < C.m) (hY : C.S.DefSet Y) (ho : IsOpen Y)
    (hW : W ∈ C.baseFamily) (hw : IsOpen W) :
    let O := Y ∩ Lift.cylinder W (Ioi 0)
    IsOpen O ∧ C.S.DefSet O := by
  have hb : Continuous (@Lift.base C.m) := (unpack C.m 1).continuous.fst
  have ht : Continuous (@Lift.last C.m) :=
    (EuclideanSpace.proj (Fin.last C.m) : Point (C.m + 1) →L[ℝ] ℝ).continuous
  exact ⟨ho.inter ((hw.preimage hb).inter (isOpen_Ioi.preimage ht)),
    Test.conj hY (((first C.m 1).mem (Nat.succ_pos _) hm hW.2.1).conj
      ((Formula.const 0).lt (coord (Fin.last C.m)) C.S))⟩

#print axioms final_domain

/-- Proposition 6.8 (prop:return, after eq:return-connection and
before eq:return-sharp). The image of the closed annular interval
is precisely the inverse image used for the work and comparison
estimates. Both endpoints of the interval are included. -/
theorem final_band (ha : a ∈ C.accessed) (hW : W ∈ C.baseFamily)
    (hpair : ∀ b ∈ W, ∀ v ∈ V₀, Lift.pair b (v * a b) ∈ Y) :
    let A := Lift.cylinder W (Ioi 0) ∩ quotient a ⁻¹' V₀
    let O := Y ∩ Lift.cylinder W (Ioi 0)
    (fun z : Point C.m × ℝ ↦ Lift.pair z.1 (z.2 * a z.1)) '' (W ×ˢ V₀) = A ∧
      A = O ∩ quotient a ⁻¹' V₀ ∧ A ⊆ O := by
  intro A O
  have hs : A ⊆ O := by
    intro y hy
    have he := hpair _ hy.1.1 _ hy.2
    unfold quotient at he
    rw [scaled_point C ha hW hy.1.1] at he
    exact ⟨he, hy.1⟩
  refine ⟨?_, Subset.antisymm (fun _ h ↦ ⟨hs h, h.2⟩) (fun _ h ↦ ⟨h.1.2, h.2⟩), hs⟩
  ext y
  constructor
  · rintro ⟨⟨b, v⟩, ⟨hb, hv⟩, rfl⟩
    have hp : 0 < a b := ha.1.1 b (hW.1 hb)
    have hv' : 0 < v := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3/5) hv.1
    obtain ⟨h₁, h₂⟩ := projections b (v * a b)
    refine ⟨⟨h₁.symm ▸ hb, show 0 < Lift.last (Lift.pair b (v * a b)) by
      rw [h₂]; exact mul_pos hv' hp⟩, ?_⟩
    change (a (Lift.base (Lift.pair b (v * a b))))⁻¹ * Lift.last (Lift.pair b (v * a b)) ∈ V₀
    rw [h₁, h₂, mul_comm v, inv_mul_cancel_left₀ hp.ne']
    exact hv
  · intro hy
    exact ⟨(Lift.base y, quotient a y), ⟨hy.1.1, hy.2⟩, scaled_point C ha hW hy.1.1⟩

#print axioms final_band

end DefinableGradient.Polar.Exclusion
