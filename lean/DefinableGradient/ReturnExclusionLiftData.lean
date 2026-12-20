module

public import DefinableGradient.ReturnExclusionRootOriginal
public import DefinableGradient.ReturnExclusionRow
public import DefinableGradient.LiftFinishOriginal
public import DefinableGradient.AnnulusQuotient

/-! # The width and observation data for the lift -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable (C : Excursions.Data)
    {a : Point C.m → ℝ} {U W : Set (Point C.m)}
    {Y : Set (Point (C.m + 1))} {q : ℕ+} {j : Point (C.m + 1) → Point q}
    {f : Point (C.m + 1) → Point (Lift.length C q + 1)}
    (ha : a ∈ C.accessed) (hU : U ∈ C.baseFamily) (ho : IsOpen U)
    (hc : ContDiffOn ℝ 3 a U) (hW : W ∈ C.baseFamily) (hw : IsOpen W) (hsub : W ⊆ U)
    (hyb : Bornology.IsBounded Y) (hyo : IsOpen Y) (hyd : C.S.DefSet Y)
    (hys : Y ⊆ Lift.cylinder U (Ioo 0 1))
    (hfb : Bornology.IsBounded (f '' Y)) (hfd : C.S.DefMap Y f) (hfc : ContDiffOn ℝ 1 f Y)
    (hpair : ∀ x ∈ W, ∀ v ∈ Icc (3 / 5 : ℝ) (9 / 10), Lift.pair x (v * a x) ∈ Y)
    (hlist : ∀ y ∈ Y, f y = Lift.list C j a y)
    (hd : ∀ x ∈ W, ∀ v ∈ Icc (3 / 5 : ℝ) (9 / 10), ∀ i,
      a x * ‖Lift.dObs f i (Lift.pair x (v * a x))‖ ≤ 1)

open WidthVisits

/-- Proposition 6.8 (prop:return, eq:return-input).
The list starts with y in exactly the order required in Setting 4.10. -/
theorem initial_coordinates (j : Point (C.m + 1) → Point q) (a : Point C.m → ℝ)
    (y : Point (C.m + 1)) (i : Fin (C.m + 1)) (h : C.m + 1 ≤ Lift.length C q + 1) :
    Lift.list C j a y (Fin.castLE h i) = y i := by
  let d := (dim C.m C.k).val
  let r := (‖y‖ ^ ((C.β : ℝ) - 1)) • y
  let x := concatenate y (flatten (Lift.frame C (Lift.base y)))
  let z := concatenate x r
  let w := concatenate z (j y)
  let s := Lift.last y / Real.sqrt ((Lift.last y)^2 + (a (Lift.base y))^2)
  let l := i.castAdd (d*d)
  let k := l.castAdd (C.m + 1)
  let u := k.castAdd q.val
  calc
    _ = w u := congrArg (fun t ↦ t u) (fstCoord_concat w (singletonCoord s))
    _ = z k := congrArg (fun t ↦ t k) (fstCoord_concat z (j y))
    _ = x l := congrArg (fun t ↦ t l) (fstCoord_concat x r)
    _ = y i := congrArg (fun t ↦ t i) (fstCoord_concat y (flatten (Lift.frame C (Lift.base y))))

#print axioms initial_coordinates

/-- Proposition 6.8 (prop:return, eq:return-input-bound).
Rewrite each point of the closed annulus as y₀(ξ, v) before using
the observation estimates. -/
theorem scaled_point {y : Point (C.m + 1)} (ha : a ∈ C.accessed)
    (hW : W ∈ C.baseFamily) (hy : Lift.base y ∈ W) :
    Lift.pair (Lift.base y) (((a (Lift.base y))⁻¹ * Lift.last y) * a (Lift.base y)) = y := by
  have hp := (ha.1.1 _ (hW.1 hy)).ne'
  rw [mul_right_comm, inv_mul_cancel₀ hp, one_mul]
  exact (splitHomeo C.m).apply_symm_apply _

#print axioms scaled_point

include ha hU ho hc hW hw hsub hyb hyo hyd hys hfb hfd hfc hpair hlist hd in
/-- Proposition 6.8 (prop:return, eq:return-lift and eq:return-pay).
Instantiate every field of Setting 4.10 from the annulus transfer,
the restricted width and the previously constructed polar matrix. -/
def liftData : Lift.DataLift := by
  let hm := (access C ha).1
  let hcol := (width_domain C ha hU ho hc).2.1
  let hq : C.m + 1 ≤ Lift.length C q + 1 := by unfold Lift.length; omega
  let u := fun y ↦ (a (Lift.base y))⁻¹ * Lift.last y
  refine { toWidth := width C ha hm hU ho hc hcol
           q := ⟨Lift.length C q + 1, Nat.succ_pos _⟩
           leQ := hq
           W := W
           window := ⟨?_, hw⟩
           u := u
           ratio := fun _ _ ↦ rfl
           annulus := Lift.cylinder W (Ioi 0) ∩ u ⁻¹' Icc (3 / 5) (9 / 10)
           annulus_eq := rfl
           O := Y
           obsDomain := ⟨fun _ hy ↦ ⟨(hys hy).1, (hys hy).2.1⟩, hyb, hyo, hyd, ?_⟩
           f := f
           obs := ⟨hfc, hfb, hfd⟩
           coordsFirst := ?_
           controlled := ?_
           proj := rowProject
           action := ?_ }
  · rw [family_eq]
    exact ⟨hW, hsub⟩
  · intro y hy
    have h := hpair _ hy.1.1 _ hy.2
    unfold u at h
    erw [scaled_point C ha hW hy.1.1] at h
    exact h
  · intro y hy i
    rw [hlist y hy]
    exact initial_coordinates C j a y i hq
  · intro y hy i
    have h := hd _ hy.1.1 _ hy.2 i
    unfold u at h
    erw [scaled_point C ha hW hy.1.1] at h
    exact h
  · intro y _ c r
    rw [rowProject_apply, (Lift.Annulus.projections c r).1, (Lift.Annulus.projections c r).2]

#print axioms liftData
#check @liftData

end DefinableGradient.Polar.Exclusion
