module

public import DefinableGradient.RowsStrip
public import DefinableGradient.InverseBlock

/-! # Chain rule for the paired observation and the unbounded row inequality -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Rows
open OMinimal Formula Minimum

variable {S : OMinimal} {m n q : ℕ} {U : Set (Point m)} {Z : Set (Point n)}
  {D : Set (Point m × Point n)} {f : Point m × Point n → Point q}
  {θ : Point m × Point n → ℝ}
variable {y : Point m}

/-- Lemma 3.10 (lem:rows), the horizontal and vertical blocks of the
derivative along the graph of a selector. -/
theorem chain {g : Point m → Point n} (hg : DifferentiableAt ℝ g y)
    (hf : DifferentiableAt ℝ f (y, g y)) (b : Point m) :
    fderiv ℝ (fun u ↦ f (u, g u)) y b =
      horizontal f y (g y) b + vertical f y (g y) (fderiv ℝ g y b) := by
  have h₁ := hf.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk hg.hasFDerivAt)
  have h₂ := hf.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk (hasFDerivAt_const (g y) y))
  have h₃ := hf.hasFDerivAt.comp (g y)
    ((hasFDerivAt_const y (g y)).prodMk (hasFDerivAt_id _))
  calc
    _ = fderiv ℝ f (y, g y) (b,fderiv ℝ g y b) := DFunLike.congr_fun h₁.fderiv b
    _ = fderiv ℝ f (y, g y) (b,0) + fderiv ℝ f (y, g y) (0,fderiv ℝ g y b) := by
      rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
    _ = _ := congrArg₂ (· + ·) (DFunLike.congr_fun h₂.fderiv.symm b)
      (DFunLike.congr_fun h₃.fderiv.symm (fderiv ℝ g y b))

/-- Lemma 3.10 (lem:rows), the chain rule estimate for one paired
observation. This same estimate applies later to each selected row. -/
theorem pair_bound {g : Point m → Point n} {w : Point m → Point (n + q)}
    (he : ∀ u, w u = concatenate (g u) (f (u, g u))) (hw : DifferentiableAt ℝ w y)
    (hf : DifferentiableAt ℝ f (y, g y)) {a : ℝ} (ha : 1 ≤ a)
    (hz : ‖vertical f y (g y)‖ ≤ a) (b : Point m) :
    ‖horizontal f y (g y) b‖ ≤ a * (2 * ‖fderiv ℝ w y b‖) := by
  have heq : unpack n q ∘ w = fun u ↦ (g u,f (u, g u)) := by
    funext u
    rw [Function.comp_apply,he,unpack_cat]
  have hd := (unpack n q).hasFDerivAt.comp y hw.hasFDerivAt
  rw [heq] at hd
  have hg : DifferentiableAt ℝ g y := hd.fst.differentiableAt
  have h₁ : fderiv ℝ g y b = fstCoord n q (fderiv ℝ w y b) := DFunLike.congr_fun hd.fst.fderiv b
  have h₂ : fderiv ℝ (fun u ↦ f (u, g u)) y b = last n q (fderiv ℝ w y b) :=
    DFunLike.congr_fun hd.snd.fderiv b
  have hleft : ‖fderiv ℝ g y b‖ ≤ ‖fderiv ℝ w y b‖ := by
    rw [h₁]
    exact (Fourth.norm_first _ _).trans_eq (congrArg norm (split_coords _))
  have hright : ‖fderiv ℝ (fun u ↦ f (u, g u)) y b‖ ≤ ‖fderiv ℝ w y b‖ := by
    rw [h₂]
    exact (chart_second_bound _ _).trans_eq (congrArg norm (split_coords _))
  have hmul := ((vertical f y (g y)).le_opNorm (fderiv ℝ g y b)).trans
    (mul_le_mul hz hleft (norm_nonneg _) (zero_le_one.trans ha))
  have h := eq_sub_of_add_eq (chain hg hf b).symm
  rw [h]
  refine (norm_sub_le _ _).trans ((add_le_add hright hmul).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right ha (norm_nonneg (fderiv ℝ w y b))]

/-- Lemma 3.10 (lem:rows, eq:row-unbounded), both inequalities at
every differentiability point of w on the witness strip. -/
theorem row_unbounded {v : Point (m + 1) → Point n} {t : ℝ}
    (hf : DifferentiableAt ℝ f (y, v (concatenate y (singletonCoord t))))
    (hw : DifferentiableAt ℝ (pair f v) (concatenate y (singletonCoord t)))
    (ha : 1 ≤ θ (y, v (concatenate y (singletonCoord t))))
    (hz : ‖vertical f y (v (concatenate y (singletonCoord t)))‖ ≤
      θ (y, v (concatenate y (singletonCoord t))))
    (ht : t⁻¹ * θ (y, v (concatenate y (singletonCoord t))) <
      ‖horizontal f y (v (concatenate y (singletonCoord t)))‖) :
    let z := v (concatenate y (singletonCoord t))
    let H := fderiv ℝ (fun u ↦ pair f v (concatenate u (singletonCoord t))) y
    t⁻¹ < (θ (y, z))⁻¹ * ‖horizontal f y z‖ ∧
      (θ (y, z))⁻¹ * ‖horizontal f y z‖ ≤ 2 * ‖H‖ := by
  intro z H
  have hp := zero_lt_one.trans_le ha
  refine ⟨(lt_inv_mul_iff₀ hp).mpr (by rw [mul_comm]; exact ht),(inv_mul_le_iff₀ hp).mpr ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hp.le (by positivity))
  intro b
  let g (u : Point m) := v (concatenate u (singletonCoord t))
  let w (u : Point m) := pair f v (concatenate u (singletonCoord t))
  have he (u) : w u = concatenate (g u) (f (u, g u)) := by
    simp only [w,g,pair,fstCoord_concat]
  have hwd : DifferentiableAt ℝ w y := hw.comp (f := fun u ↦
    concatenate u (singletonCoord t)) y
    ((unpack m 1).symm.differentiableAt.comp y
      (differentiableAt_id.prodMk (differentiableAt_const (singletonCoord t))))
  refine (pair_bound he hwd hf ha hz b).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (H.le_opNorm b) zero_le_two) hp.le

#print axioms chain
#print axioms pair_bound
#print axioms row_unbounded

end DefinableGradient.NormalChart.Rows
