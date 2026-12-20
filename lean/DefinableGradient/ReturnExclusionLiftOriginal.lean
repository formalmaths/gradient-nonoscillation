module

public import DefinableGradient.ReturnExclusionLiftDet
public import DefinableGradient.ReturnExclusionFieldConstants

/-! # The lifted matrices and payment estimates -/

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

/-- Proposition 6.8 (prop:return, eq:return-lift and eq:return-pay).
Apply the triangular lift on U′ with W₁ as window. Its determinant
is nonzero since the first factor has positive determinant and the
second is invertible throughout the positive cylinder. -/
theorem lifted :
    let D := liftData C ha hU ho hc hW hw hsub hyb hyo hyd hys hfb hfd hfc hpair hlist hd
    ∃ G : Set (Point C.m), G ∈ D.family ∧ IsOpen G ∧
    ∃ E : Point C.m → Mat (C.m + 1),
    ∃ R : Point (C.m + 1) → Mat (C.m + 1),
    ∃ Z : Point C.m → Point ((C.m + 1) * (C.m + 1 + 1)),
    let X := Lift.cylinder G (Ioi 0)
    ContDiffOn ℝ 1 E G ∧ C.S.DefMap G (flatten ∘ E) ∧
    ContDiffOn ℝ 1 R X ∧ C.S.DefMatrix X R ∧
    ContDiffOn ℝ 1 Z G ∧ Bornology.IsBounded (Z '' G) ∧ C.S.DefMap G Z ∧ G ⊆ W ∧
    (∀ b ∈ G, 0 < (E b).det) ∧
    (∀ y ∈ X, R y = E (Lift.base y) * rowProject y) ∧
    (∀ y ∈ X, (R y).det ≠ 0) ∧
    Lift.Jet D G E R ∧ Lift.Cover D G R ∧
    (∀ y ∈ D.annulus, Lift.base y ∈ G → ∀ v : Point (C.m + 1),
      ‖toEuclideanLin (R y) v‖ ≤ kappa C * Lift.last y *
        (‖fderiv ℝ Z (Lift.base y) (Lift.base v)‖ + |fderiv ℝ D.u y v|)) := by
  intro D
  obtain ⟨G, hG, hoG, E, R, Z, he, he', hr, hr', hz, hb, hz', hs, hdet, _, hp, hjet, hpay, hzv⟩ :=
    Lift.lift_original D
  refine ⟨G, hG, hoG, E, R, Z, he, he', hr, hr', hz, hb, hz', hs, hdet, hp, ?_, hjet, hpay, hzv⟩
  intro y hy
  erw [hp y hy, Matrix.det_mul]
  have h : (D.proj y).det ≠ 0 := projection_det (m := C.m) (y := y) hy.2
  exact mul_ne_zero (hdet _ hy.1).ne' h

#print axioms lifted

end DefinableGradient.Polar.Exclusion
