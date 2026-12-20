module

public import DefinableGradient.ReturnExclusionWitnessData

/-! # Smoothness and definability of the radius ratio -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Return

open Levels.Choice Levels.EnergyBands Lift.Annulus
variable {m : ℕ} {a : Point m → ℝ} {U : Set (Point m)} {O : Set (Point (m + 1))}

/-- Proposition 6.8 (prop:return, nri:witness and eq:return-contacts).
The ratio is continuously differentiable on every set over the
smooth base U′, in particular on the whole positive cylinder. -/
theorem witness_smooth (hc : ContDiffOn ℝ 3 a U) (hp : ∀ x ∈ U, 0 < a x)
    (hs : MapsTo Lift.base O U) : ContDiffOn ℝ 1 (quotient a) O := by
  have h : ContDiffOn ℝ 1 (a ∘ Lift.base) O :=
    (hc.of_le (by norm_num)).comp (unpack m 1).contDiff.fst.contDiffOn hs
  exact (h.inv (fun _ hy ↦ (hp _ (hs hy)).ne')).mul
    (EuclideanSpace.proj (Fin.last m) : Point (m + 1) →L[ℝ] ℝ).contDiff.contDiffOn

/-- Proposition 6.8 (prop:return, nri:witness). Clear the positive
width in the graph of the radius ratio, then take the definable
gradient on the open testing domain. -/
theorem witness_gradient {S : OMinimal} (hm : 0 < m) (hc : ContDiffOn ℝ 3 a U)
    (hp : ∀ x ∈ U, 0 < a x) (hd : S.DefScalar U a)
    (hs : MapsTo Lift.base O U) (ho : IsOpen O) (hO : S.DefSet O) :
    S.DefMap O (gradient (quotient a)) := by
  apply gradient_def S (n := ⟨m + 1,Nat.succ_pos _⟩) ho (witness_smooth hc hp hs)
  let y := fstCoord (m+1) 1
  let r := fun w ↦ last (m+1) 1 w 0
  have ht : Test S (fun w : Point (m+1+1) ↦ y w ∈ O ∧ ∃ b : ℝ,
      (Lift.base (y w) ∈ U ∧ b = a (Lift.base (y w))) ∧
      b * r w = Lift.last (y w)) := by
    apply ((first _ _).mem (Nat.succ_pos _) (Nat.succ_pos _) hO).conj
    apply exists_real (Nat.succ_pos _)
    have hx : Tuple (fun w ↦ Lift.base (y w)) := fun i ↦ first (m+1) 1 (i.castAdd 1)
    exact (scalar hd (Nat.succ_pos _) hm (hx.lift 1) (second _ 1 0)).conj
      (((second _ 1 0).mul ((second (m+1) 1 0).lift 1)).eq
        ((first (m+1) 1 (Fin.last m)).lift 1) S)
  apply scalar_of_test
  apply iff_test ht
  intro w
  change _ ↔ y w ∈ O ∧ r w = (a (Lift.base (y w)))⁻¹ * Lift.last (y w)
  constructor
  · rintro ⟨hw,b,⟨hb,rfl⟩,he⟩
    exact ⟨hw,by rw [← he,inv_mul_cancel_left₀ (hp _ hb).ne']⟩
  · rintro ⟨hw,he⟩
    exact ⟨hw,_,⟨hs hw,rfl⟩,by rw [he,mul_inv_cancel_left₀ (hp _ (hs hw)).ne']⟩

#print axioms witness_smooth
#print axioms witness_gradient


end DefinableGradient.Polar.Exclusion
