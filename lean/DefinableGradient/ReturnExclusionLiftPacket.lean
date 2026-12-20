module

public import DefinableGradient.ReturnExclusionLiftOriginal
public import DefinableGradient.ReturnExclusionLiftRatio

/-! # Recovering the control observations from the payment estimate -/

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

include hyo hlist in
/-- Proposition 6.8 (prop:return, eq:return-pay, eq:return-control-cover).
Read the normalized height and every component of j in the payment
estimate. Equality on the open observation set gives equality of the
differentials at the point under test. -/
theorem list_controls {y : Point (C.m + 1)} (hy : y ∈ Y) (R : Mat (C.m + 1))
    (hpay : ∀ (w : Point (C.m + 1)) i, Lift.last y * |Lift.dObs f i y w| ≤
      kappa C * ‖toEuclideanLin R w‖) (w : Point (C.m + 1)) :
    let K := kappa C * ‖toEuclideanLin R w‖
    Lift.last y * |fderiv ℝ (Lift.Annulus.height a) y w| ≤ K ∧
      ∀ r, Lift.last y * |fderiv ℝ (fun z ↦ j z r) y w| ≤ K := by
  let m := C.m + 1
  let d := (dim C.m C.k).val
  let n := m + d * d + m
  let g := fun z : Point m ↦ concatenate
    (concatenate z (flatten (Lift.frame C (Lift.base z)))) (‖z‖ ^ ((C.β : ℝ) - 1) • z)
  have h (l : Point m → ℝ) (i : Fin (Lift.length C q + 1))
      (he : ∀ z, Lift.list C j a z i = l z) :
      Lift.last y * |fderiv ℝ l y w| ≤ kappa C * ‖toEuclideanLin R w‖ := by
    have hh : l =ᶠ[𝓝 y] (fun z ↦ f z i) := by
      filter_upwards [hyo.mem_nhds hy] with z hz
      rw [hlist z hz, he]
    rw [hh.fderiv_eq]
    exact hpay w i
  refine ⟨h _ (Fin.last _) ?_, fun r ↦ h _ ((r.natAdd n).castAdd 1) ?_⟩
  · intro z
    exact (Lift.Annulus.projections (concatenate (g z) (j z)) (Lift.Annulus.height a z)).2
  · intro z
    let b := concatenate (g z) (j z)
    calc
      _ = b (r.natAdd n) := congrArg (fun x ↦ x (r.natAdd n))
        (fstCoord_concat b (singletonCoord (Lift.Annulus.height a z)))
      _ = _ := congrArg (fun x ↦ x r) (last_concat (g z) (j z))

#print axioms list_controls

end DefinableGradient.Polar.Exclusion
