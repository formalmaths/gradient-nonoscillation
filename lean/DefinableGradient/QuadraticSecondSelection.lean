module

public import DefinableGradient.QuadraticRescaling
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! # The second application of differentiation of a definable limit -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Barrier
open OMinimal Formula Minimum

/-- The scalar output in the second application of Lemma 2.53 is ℝ¹. -/
def scalarIsometry : ℝ →ₗᵢ[ℝ] Point 1 where
  toFun := singletonCoord
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl
  norm_map' t := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),EuclideanSpace.norm_sq_eq,Fin.sum_univ_one]
    rfl

/-- Lemma 2.55 (nri:s2:quadratic), the derivative equality for the
scalar rescaling is an equality of continuous linear maps. -/
theorem scalar_base_derivative {m : ℕ} (v : Point m → ℝ) (x : Point m) (s : ℝ) :
    fderiv ℝ (fun y ↦ (s ^ 2)⁻¹ * v y) x = (s ^ 2)⁻¹ • fderiv ℝ v x := by
  change fderiv ℝ ((s ^ 2)⁻¹ • v) x = _
  rw [fderiv_const_smul_field,Pi.smul_apply]

/-- Lemma 2.55 (nri:s2:quadratic), the scalar coordinate identification
in the identity D_b ψ = s⁻² D_b g preserves the derivative norm. -/
theorem scalar_base_rescaling {m : ℕ} {v : Point m → ℝ} {x : Point m}
    (hv : DifferentiableAt ℝ v x) (s : ℝ) :
    ‖fderiv ℝ (fun y ↦ (s ^ 2)⁻¹ • singletonCoord (v y)) x‖ =
      (s ^ 2)⁻¹ * ‖fderiv ℝ v x‖ := by
  have hd : DifferentiableAt ℝ (fun y ↦ (s ^ 2)⁻¹ * v y) x := hv.const_mul _
  have he : (fun y ↦ (s ^ 2)⁻¹ • singletonCoord (v y)) =
      scalarIsometry.toContinuousLinearMap ∘ (fun y ↦ (s ^ 2)⁻¹ * v y) := rfl
  rw [he,scalarIsometry.toContinuousLinearMap.fderiv_comp_left hd,
    LinearIsometry.norm_toContinuousLinearMap_comp,scalar_base_derivative,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]

/-- Lemma 2.55 (nri:s2:quadratic). Apply Lemma 2.53 to
ψ(b,s) = s⁻²g(b,s) and the identically zero scalar limit on A. Its horizontal
derivative is s⁻²D_b g on the open strip. -/
theorem second_selection {S : OMinimal} {m : ℕ} {A : Set (Point m)} {T : Set (Point (m + 1))}
    {g : Point (m + 1) → ℝ} (ha : IsOpen A) (hdA : S.DefSet A)
    (hT : IsOpen T) (hdT : S.DefSet T)
    (hTA : ∀ z ∈ T, fstCoord m 1 z ∈ A ∧ 0 < last m 1 z 0)
    (hg : S.DefScalar T g) (hc : ContDiffOn ℝ 1 g T)
    (hstrip : ∀ x ∈ A, ∃ b > (0 : ℝ), ∀ s ∈ Ioo 0 b, concatenate x (singletonCoord s) ∈ T)
    (hlim : ∀ x ∈ A, Tendsto (fun s : ℝ ↦ (s ^ 2)⁻¹ * |g (concatenate x (singletonCoord s))|)
      (𝓝[>] 0) (𝓝 0)) :
    ∃ B ⊆ A, IsOpen B ∧ S.DefSet B ∧ dimension (A \ B) < (m : EReal) ∧
      ∀ x ∈ B, Tendsto (fun s : ℝ ↦ (s ^ 2)⁻¹ *
        ‖fderiv ℝ (fun y ↦ g (concatenate y (singletonCoord s))) x‖) (𝓝[>] 0) (𝓝 0) := by
  let ψ (z : Point (m + 1)) : Point 1 := ((last m 1 z 0) ^ 2)⁻¹ • singletonCoord (g z)
  have hdψ : S.DefMap T ψ := divide_def (Nat.succ_pos _) one_pos hg (second m 1 0).sq
    (fun z hz ↦ pow_ne_zero _ (hTA z hz).2.ne')
  have hl (x) (hx : x ∈ A) :
      Tendsto (fun s ↦ ψ (concatenate x (singletonCoord s))) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine (hlim x hx).congr (fun s ↦ ?_)
    simp only [ψ,last_concat]
    change _ = ‖(s ^ 2)⁻¹ • scalarIsometry (g (concatenate x (singletonCoord s)))‖
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),scalarIsometry.norm_map,
      Real.norm_eq_abs]
  obtain ⟨B,hBA,ho,hd,O,hOT,_,_,hs,_,hder⟩ :=
    differentiate_zero (k := 1) ha hdA hdT hTA hdψ hstrip hl
  refine ⟨B,hBA,ho,hd,hs,?_⟩
  intro x hx
  obtain ⟨b,hb,hO,hbnd⟩ := hder x hx
  obtain ⟨hbase,_⟩ := split_derivative_limit
    (Eventually.of_forall fun s ↦ norm_nonneg _) (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_nonneg (show 0 < s from hs).le (norm_nonneg _)) hbnd
  apply hbase.congr'
  filter_upwards [Ioo_mem_nhdsGT hb] with s hs
  have hf := (hc.contDiffAt (hT.mem_nhds (hOT (hO s hs)))).differentiableAt one_ne_zero
  have hv : DifferentiableAt ℝ (fun y ↦ g (concatenate y (singletonCoord s))) x :=
    hf.comp x ((Unary.horizontal_smooth s).differentiable one_ne_zero x)
  simp only [ψ,last_concat]
  exact scalar_base_rescaling hv s

#print axioms scalarIsometry
#print axioms scalar_base_derivative
#print axioms scalar_base_rescaling
#print axioms second_selection
end DefinableGradient.Barrier
