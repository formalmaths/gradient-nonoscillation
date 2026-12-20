module

public import DefinableGradient.TangentOriginalEnd

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Integral bounds for projection and l’Hôpital’s rule -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.Observations.Tangent
open Time Formula Minimum OMinimal

open intervalIntegral
variable {J : Set ℝ} {n : ℕ} {x : ℝ → Point n} {h : ℝ → ℝ} {s t : ℝ}

/-- Corollary 8.7 (nri:unit-tangent), eq:obs-displacement.
Integrating a derivative bound over a compact segment gives the
corresponding bound on the displacement. -/
theorem displacement (ho : IsOpen J) (hc : Convex ℝ J) (hx : ContDiffOn ℝ 1 x J)
    (hh : ContDiffOn ℝ 1 h J) {L : ℝ} (hs : s ∈ J) (ht : t ∈ J)
    (hst : s < t) (hb : ∀ r ∈ Icc s t, ‖deriv x r‖ ≤ L * deriv h r) :
    ‖x t - x s‖ ≤ L * (h t - h s) := by
  have hu := (convex_iff_ordConnected.mp hc).uIcc_subset hs ht
  have hi : IntervalIntegrable (deriv x) volume s t :=
    ((hx.continuousOn_deriv_of_isOpen ho le_rfl).mono hu).intervalIntegrable
  have hj : IntervalIntegrable (deriv h) volume s t :=
    ((hh.continuousOn_deriv_of_isOpen ho le_rfl).mono hu).intervalIntegrable
  have he := integral_eq_sub_of_hasDerivAt (fun r hr ↦
    ((hx.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds (hu hr))).hasDerivAt) hi
  have hf := integral_eq_sub_of_hasDerivAt (fun r hr ↦
    ((hh.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds (hu hr))).hasDerivAt) hj
  rw [← he,← hf,← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.norm_integral_le_integral_norm hst.le).trans
    (integral_mono_on hst.le hi.norm (hj.const_mul _) hb)

#print axioms displacement

/-- Corollary 8.7 (nri:unit-tangent), eq:obs-ratio. The increment
estimate in vector-valued l’Hôpital’s rule. Integrate the derivative of
the residual on any interval after the ratio of derivatives is close. -/
theorem ratio_increment (ho : IsOpen J) (hc : Convex ℝ J)
    (hx : ContDiffOn ℝ 1 x J) (hh : ContDiffOn ℝ 1 h J)
    {e : Point n} {l : ℝ} (hl : l ∈ J)
    (hp : ∀ t ∈ J ∩ Ioi l, 0 < deriv h t)
    (ht : EndZero J (fun r ↦ ‖(deriv h r)⁻¹ • deriv x r - e‖)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b ∈ J ∩ Ioi l, ∀ s ∈ J ∩ Ioi b, ∀ t ∈ J ∩ Ioi s,
      ‖(x t - h t • e) - (x s - h s • e)‖ ≤ δ * (h t - h s) := by
  obtain ⟨a,ha,ha'⟩ := ht δ hδ
  obtain ⟨b,hb,hlb,hab⟩ := later ho hl ha
  refine ⟨b,⟨hb,hlb⟩,?_⟩
  intro s hs t ht
  have hr : ContDiffOn ℝ 1 (fun r ↦ x r - h r • e) J := hx.sub (hh.smul contDiffOn_const)
  apply displacement ho hc hr hh hs.1 ht.1 ht.2
  intro r hu
  have hJ := (convex_iff_ordConnected.mp hc).out hs.1 ht.1 hu
  have hbr := lt_of_lt_of_le hs.2 hu.1
  have hp' := hp _ ⟨hJ,hlb.trans hbr⟩
  have hd := ((hx.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds hJ)).hasDerivAt
  have he := ((hh.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds hJ)).hasDerivAt
  have heq : deriv x r - deriv h r • e =
      deriv h r • ((deriv h r)⁻¹ • deriv x r - e) := by
    rw [smul_sub,smul_inv_smul₀ hp'.ne']
  change ‖deriv (x - fun y ↦ h y • e) r‖ ≤ _
  rw [(hd.sub (he.smul_const e)).deriv,heq,norm_smul,Real.norm_of_nonneg hp'.le,mul_comm δ]
  exact mul_le_mul_of_nonneg_left (ha' r ⟨hJ,hab.trans hbr⟩).le hp'.le

#print axioms ratio_increment

/-- Corollary 8.7 (nri:unit-tangent), eq:obs-ratio. Rescale the
residual by the absolute denominator in either l’Hôpital case. -/
theorem ratio_norm (X e : Point n) (a : ℝ) (ha : a ≠ 0) :
    ‖a⁻¹ • X - e‖ = ‖X - a • e‖ / |a| := by
  rw [← inv_smul_smul₀ ha e,← smul_sub,norm_smul,norm_inv,Real.norm_eq_abs,
    smul_inv_smul₀ ha,div_eq_inv_mul]

#print axioms ratio_norm

end DefinableGradient.Observations.Tangent
