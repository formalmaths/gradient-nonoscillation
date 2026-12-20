module

public import DefinableGradient.ComparisonOrdinary

/-! # The two derivative tests for the comparison rows -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Comparison
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace Sample
variable (C : DataLift) {b c w : Point C.m} {y z v : Point (C.m + 1)}
    {G : Set (Point C.m)} {Λ : ℝ}
    {E : Point C.m → Mat (C.m + 1)} {L : Point (C.m + 1) → Mat (C.m + 1)}
    {j : Fin (C.m + 1)}

/-- Lemma 4.12 (nri:rows, eq:lift-test). Differentiate every prescribed
Jacobian entry on O, then apply Cauchy–Schwarz in both indices. -/
theorem jacobian_test (σ : Fin (dim C.m C.k) → Fin C.m → Fin C.q)
    (hσ : ∀ x ∈ C.O, ∀ i l, C.f x (σ i l) = jacobian C.P (base x) i l)
    (hcov : Cover C G L) (hy : y ∈ C.annulus) (hb : base y ∈ G) (v : Point (C.m + 1)) :
    Lift.last y * ‖fderiv ℝ (fderiv ℝ C.P) (base y) (base v)‖ ≤
      Real.sqrt (((dim C.m C.k).val : ℝ) * C.m) * C.κ * ‖toEuclideanLin (L y) v‖ := by
  have ha := annular C hy
  have hs : 0 < Lift.last y := ha.2.1.2
  have hp := (Barrier.NoReturn.position C.toNormal).1.contDiffAt (C.base.1.mem_nhds ha.2.1.1)
  have hd := (hp.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [Real.sqrt_mul (by positivity),mul_comm (Real.sqrt _),mul_assoc,mul_assoc,
    ← Real.norm_of_nonneg hs.le,← norm_smul]
  apply FrameWeighted.op_bound _ (by unfold DataLift.κ; positivity)
  intro l i
  let e := EuclideanSpace.basisFun (Fin C.m) ℝ l
  let R : Point (dim C.m C.k) →L[ℝ] ℝ := EuclideanSpace.proj i
  have ht := R.hasFDerivAt.comp y ((Freezing.evaluation hd.hasFDerivAt e).comp y
    (show HasFDerivAt base foot y from foot.hasFDerivAt))
  have he := ht.congr_of_eventuallyEq (f₁ := fun x ↦ C.f x (σ i l)) (by
    filter_upwards [C.obsDomain.2.2.1.mem_nhds ha.1] with x hx
    rw [hσ x hx]
    change jacobian C.P (base x) i l = fderiv ℝ C.P (base x) e i
    have h : toEuclideanLin (jacobian C.P (base x)) e = fderiv ℝ C.P (base x) e := by
      simp only [jacobian,LinearEquiv.apply_symm_apply,ContinuousLinearMap.coe_coe]
    rw [← h]
    unfold e
    rw [EuclideanSpace.basisFun_apply]
    change jacobian C.P (base x) i l = (jacobian C.P (base x) *ᵥ Pi.single l 1) i
    rw [mulVec_single_one]
    rfl)
  have hh := hcov y hy hb v (σ i l)
  change |Lift.last y * fderiv ℝ (fderiv ℝ C.P) (base y) (base v) e i| ≤ _
  rw [abs_mul,abs_of_pos hs]
  unfold dObs at hh
  rw [he.fderiv] at hh
  exact hh

/-- Lemma 4.12 (nri:rows, eq:lift-test). Differentiate the radial entries,
apply the lower speed from 2.11(iv), and retain both inequalities. -/
theorem radial_test (τ : Fin (C.m + 1) → Fin C.q)
    (hτ : ∀ x ∈ C.O, ∀ j, C.f x (τ j) =
      (‖x‖ ^ ((C.β : ℝ) - 1) • x : Point (C.m + 1)) j)
    (hcov : Cover C G L) (hy : y ∈ C.annulus) (hb : base y ∈ G)
    (hr : C.a (base y) < ‖base y‖) (v : Point (C.m + 1)) :
    let Ψ := fun x : Point (C.m + 1) ↦ ‖x‖ ^ ((C.β : ℝ) - 1) • x
    let s := Lift.last y
    s * ‖base y‖ ^ ((C.β : ℝ) - 1) * ‖base v‖ ≤ 2*s*‖fderiv ℝ Ψ y v‖ / (C.β : ℝ) ∧
    2*s*‖fderiv ℝ Ψ y v‖ / (C.β : ℝ) ≤
      2 * Real.sqrt (C.m + 1 : ℝ) * C.κ * ‖toEuclideanLin (L y) v‖ / (C.β : ℝ) := by
  intro Ψ s
  let p : ℕ+ := ⟨C.m + 1,Nat.succ_pos _⟩
  have ha := annular C hy
  have hs : 0 < s := ha.2.1.2
  have hβ : 0 < (C.β : ℝ) := by exact_mod_cast C.flow.hβ.1
  have hn : y ≠ 0 := fun h ↦ hs.ne' (by unfold s; rw [h]; rfl)
  have hd : DifferentiableAt ℝ Ψ y :=
    ((Weight.norm_power_derivative (q := p) y hn _).smul (hasFDerivAt_id y)).differentiableAt
  constructor
  · have ht := (Weight.psi_speed (q := p) C.β C.flow.hβ ⟨y,hn⟩ v).1
    have ho : IsOpen (Weight.V p) := isOpen_ne_fun continuous_id continuous_const
    rw [fderivWithin_of_isOpen ho hn,Weight.extend_psi] at ht
    change (C.β : ℝ) * ‖y‖ ^ ((C.β : ℝ) - 1) * ‖v‖ ≤ ‖fderiv ℝ Ψ y v‖ at ht
    have hv : ‖base v‖ ≤ ‖v‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),split_sq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    rw [le_div_iff₀ hβ]
    refine le_trans (b := s * (2 * ‖y‖ ^ ((C.β : ℝ) - 1)) * ‖v‖ * C.β) ?_ ?_
    · gcongr
      exact (radii C hy hr).2
    · linarith only [mul_le_mul_of_nonneg_left ht hs.le]
  · have hc : ‖s • fderiv ℝ Ψ y v‖ ≤
        Real.sqrt (↑(C.m + 1 : ℕ)) * (C.κ * ‖toEuclideanLin (L y) v‖) := by
      apply FrameWeighted.column_bound _ (by unfold DataLift.κ; positivity)
      intro j
      have he : (fun x ↦ C.f x (τ j)) =ᶠ[𝓝 y] fun x ↦ Ψ x j :=
        (C.obsDomain.2.2.1.eventually_mem ha.1).mono fun x hx ↦ hτ x hx j
      have h := hcov y hy hb v (τ j)
      unfold dObs at h
      rw [he.fderiv_eq] at h
      change |s * fderiv ℝ Ψ y v j| ≤ _
      rw [abs_mul,abs_of_pos hs]
      have hj : fderiv ℝ (fun x ↦ Ψ x j) y v = fderiv ℝ Ψ y v j :=
        FrameWeighted.D_coord hd v j
      rwa [hj] at h
    rw [norm_smul,Real.norm_of_nonneg hs.le,Nat.cast_add,Nat.cast_one] at hc
    apply div_le_div_of_nonneg_right _ hβ.le
    linarith only [hc]

#print axioms jacobian_test
#print axioms radial_test

end DefinableGradient.Lift.Comparison
