module

public import DefinableGradient.SphereFieldTests

/-! # The graph of the polar inverse velocity -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Comparison
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {n : ℕ} {u : Point n → Point (C.m + 1)} {z : Point n → Point C.k}
  {p : Point (C.m + 1) × Point C.k}

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-inverse). Differentiating
the left inverse on T gives injectivity of the chart differential. -/
theorem chart_inj {x} (hx : x ∈ C.T) : Function.Injective (fderiv ℝ C.Φ x) := by
  have hf := (C.chart.1.contDiffAt (C.tube.2.1.mem_nhds hx)).differentiableAt one_ne_zero
  have hi := (C.chart.2.1.contDiffAt
    (C.openV.mem_nhds (C.chart.2.2.1 hx))).differentiableAt one_ne_zero
  have he : id =ᶠ[𝓝 x] C.invΦ ∘ C.Φ := by
    filter_upwards [C.tube.2.1.mem_nhds hx] with y hy
    exact (C.chart.2.2.2.2.1 hy).symm
  have hl := ((hi.hasFDerivAt.comp x hf.hasFDerivAt).congr_of_eventuallyEq he).unique
    (hasFDerivAt_id x)
  have h : Function.LeftInverse (fderiv ℝ C.invΦ (C.Φ x)) (fderiv ℝ C.Φ x) :=
    fun v ↦ DFunLike.congr_fun hl v
  exact h.injective

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-inverse). The matrix
action in joint coordinates is the original differential applied to
the two components of the velocity. -/
theorem chart_action {x} (hx : x ∈ physical C) (w : Point (dim C.m C.k)) :
    toEuclideanLin (Barrier.NoReturn.derMatrix C.toNormal x) w =
      fderiv ℝ C.Φ (unpack C.m C.k.val x) (unpack C.m C.k.val w) := by
  refine (Barrier.NoReturn.der_action C.toNormal x w).trans ?_
  have hf := (C.chart.1.contDiffAt (C.tube.2.1.mem_nhds hx.1)).differentiableAt one_ne_zero
  have h := hf.hasFDerivAt.comp x (unpack C.m C.k.val).hasFDerivAt
  exact DFunLike.congr_fun h.fderiv w

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-inverse). The graph of
the inverse velocity is characterized by a linear equation. -/
theorem velocity_iff (hp : p ∈ sphere C) (w : Point (dim C.m C.k)) :
    toEuclideanLin (Barrier.NoReturn.derMatrix C.toNormal (scaled C p)) w =
        C.X (Barrier.NoReturn.chartMap C.toNormal (scaled C p)) ↔
      w = concatenate (L.b p) (L.v p) := by
  have hx := ((mem_disk C).mp hp.1).2
  have he := L.velocity p hp
  dsimp only at he
  rw [L.radius _ hp.1.1] at he
  rw [chart_action C hx]
  change fderiv ℝ C.Φ (unpack C.m C.k.val (scaled C p)) (unpack C.m C.k.val w) =
    C.X (C.Φ (unpack C.m C.k.val (scaled C p))) ↔ _
  unfold scaled
  rw [unpack_cat,← he,(chart_inj C hp.1.2.1).eq_iff]
  exact ((unpack C.m C.k.val).toEquiv.eq_symm_apply).symm

#print axioms chart_inj
#print axioms chart_action
#print axioms velocity_iff

end DefinableGradient.Polar.Comparison
