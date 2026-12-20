module

public import DefinableGradient.LiftRowsSup

/-! # Polynomial equations for the weighted evaluations -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Sample
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace
variable (C : DataLift) {b c : Point C.m} {y z v : Point (C.m + 1)}
    {Y : Mat (C.m + 1)} {i : Fin C.q}

/-- Lemma 4.11 (nri:pk:lift, eq:lift-weight). The coordinate equations
for a weighted row after clearing the positive denominator. -/
theorem weighted_iff (hb : b ∈ C.U) (z v : Point (C.m + 1)) (i : Fin C.q) :
    let g := gradient (fun z ↦ C.f z i) z
    let e := EuclideanSpace.basisFun (Fin (C.m + 1)) ℝ
    v = weighted C b i z ↔ ∀ j,
      (1 + ‖displacement C b z‖^2)^2 * (1 + C.a b * ‖g‖) * v j =
        ⟪g, direction z (e j)⟫ := by
  intro g e
  have ha := C.width.2.1 b hb
  have hg : ‖g‖ = ‖dObs C.f i z‖ := by
    rw [← (toDual ℝ (Point (C.m + 1))).norm_map,show toDual ℝ _ g = dObs C.f i z
      from toDual_gradient]
  have hw : weight C b i z =
      ((1 + ‖displacement C b z‖^2)^2 * (1 + C.a b * ‖g‖))⁻¹ := by
    rw [weight,hg,mul_inv,div_eq_mul_inv]
  have he (j) : v j = weighted C b i z j ↔
      (1 + ‖displacement C b z‖^2)^2 * (1 + C.a b * ‖g‖) * v j =
        ⟪g,direction z (e j)⟫ := by
    change v j = weight C b i z * ((toDual ℝ _).symm (functional C i z)) j ↔ _
    rw [Rows.coordinates,hw,eq_inv_mul_iff_mul_eq₀ (by positivity)]
    unfold g
    rw [inner_gradient_left]
    rfl
  exact ⟨fun h j ↦ (he j).mp (by rw [h]),fun h ↦ by ext j; exact (he j).mpr (h j)⟩

/-- Lemma 4.11 (nri:pk:lift, eq:lift-select). Test the row equations
with quantified values for the reciprocal width and gradient norm. -/
theorem equations_test {k : ℕ} (hk : 0 < k) {x : Point k → Point C.m}
    {w g r : Point k → Point (C.m + 1)} {t : Point k → ℝ}
    (hx : Tuple x) (hw : Tuple w) (hg : Tuple g) (hr : Tuple r) (ht : Term t) :
    Test C.S (fun y ↦ ∃ u n : ℝ, t y * u = 1 ∧ 0 ≤ n ∧ n^2 = ‖g y‖^2 ∧
      ∀ j, (1 + ‖u • (w y - horizontal (x y))‖^2)^2 * (1 + t y * n) * r y j =
        ⟪g y,direction (w y) (EuclideanSpace.basisFun (Fin (C.m + 1)) ℝ j)⟫) := by
  have hi : Tuple (fun y ↦ horizontal (x y)) := hx.cat (Formula.const 0).single
  have hd (v : Point (C.m + 1)) : Tuple (fun y ↦ direction (w y) v) :=
    fun j ↦ (Formula.const (horizontal (base v) j)).add ((Formula.const (Lift.last v)).mul (hw j))
  apply exists_real hk
  apply exists_real (Nat.succ_pos _)
  have hu := (second k 1 0).lift 1
  have hn := second (k+1) 1 0
  have hξ : Tuple (fun y ↦ Formula.last k 1 (fstCoord (k+1) 1 y) 0 •
      (w (fstCoord k 1 (fstCoord (k+1) 1 y)) -
        horizontal (x (fstCoord k 1 (fstCoord (k+1) 1 y))))) :=
    fun j ↦ hu.mul ((((hw.sub hi) j).lift 1).lift 1)
  refine Test.conj ((((ht.lift 1).lift 1).mul hu).eq (Formula.const 1) C.S)
    (((Formula.const 0).le hn C.S).conj ((hn.sq.eq ((hg.sq.lift 1).lift 1) C.S).conj
      (Test.all _ ?_)))
  intro j
  exact (((((Formula.const 1).add hξ.sq).sq.mul
    ((Formula.const 1).add (((ht.lift 1).lift 1).mul hn))).mul
    (((hr j).lift 1).lift 1))).eq
      (((ProfileJet.inner_term hg (hd _)).lift 1).lift 1) C.S

#print axioms weighted_iff
#print axioms equations_test

end DefinableGradient.Lift.Sample
