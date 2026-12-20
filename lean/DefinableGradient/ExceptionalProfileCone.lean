module

public import DefinableGradient.ExceptionalProfileApprox
public import DefinableGradient.Sphere

/-! # Strict cones about the limiting secant -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ExceptionalProfile
open Matrix OMinimal Formula Minimum Time FrameRows

open Exceptional Polar

/-- Lemma 3.35(iii) (nri:r3:good, eq:s3-cone). The strict inequalities
hold on a neighborhood of a member of the given secant sequence. -/
theorem cone {k : ℕ+} {A : Mat k} {Γ : Set (Point k)} {w : ℕ → Point k} {p e : Point k}
    (hs : Secants A Γ w p e) {θ : ℝ} (ht : θ ∈ Ioo (0 : ℝ) 1) :
    ∃ i : ℕ, ∃ α ∈ Ioo (0 : ℝ) θ, ∀ q : Point k, ‖q - toEuclideanLin A (w i)‖ < α →
      α < ⟪e,q - p⟫ ∧ ⟪e,q - p⟫ < θ ∧ ‖Polar.project e (q - p)‖ < θ * ⟪e,q - p⟫ := by
  obtain ⟨he,hw,hp,hd⟩ := hs
  let z := fun i ↦ toEuclideanLin A (w i) - p
  let d := fun i ↦ ‖z i‖⁻¹ • z i
  have hi : ⟪e,e⟫ = 1 := by rw [real_inner_self_eq_norm_sq,he,one_pow]
  have hz : Polar.project e e = 0 := by rw [Polar.project,hi,one_smul,sub_self]
  have h₁ : Tendsto (fun i ↦ ⟪e,d i⟫) atTop (𝓝 ⟪e,e⟫) :=
    tendsto_const_nhds.inner hd
  have h₂ : Tendsto (fun i ↦ ‖Polar.project e (d i)‖) atTop (𝓝 ‖Polar.project e e‖) :=
    (hd.sub (h₁.smul tendsto_const_nhds)).norm
  have h₃ : Tendsto (fun i ↦ ⟪e,z i⟫) atTop (𝓝 ⟪e,p - p⟫) :=
    tendsto_const_nhds.inner (hp.sub tendsto_const_nhds)
  obtain ⟨i,hi₁,hi₂,hi₃⟩ := ((h₁.eventually (Ioi_mem_nhds (by rw [hi]; exact zero_lt_one))).and
    ((h₂.eventually_lt (tendsto_const_nhds.mul h₁)
      (by rw [hz,norm_zero,hi,mul_one]; exact ht.1 : ‖Polar.project e e‖ < θ * ⟪e,e⟫)).and
      (h₃.eventually (Iio_mem_nhds (by rw [sub_self,inner_zero_right]; exact ht.1))))).exists
  have hn : 0 < ‖z i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hw i).2)
  change 0 < ⟪e,d i⟫ at hi₁
  change ⟪e,z i⟫ < θ at hi₃
  have hpi : Polar.project e (d i) = ‖z i‖⁻¹ • Polar.project e (z i) := by
    simp only [d,Polar.project,real_inner_smul_right,smul_sub,smul_smul]
  rw [hpi,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hn).le] at hi₂
  simp only [d,real_inner_smul_right] at hi₁ hi₂
  have ha := pos_of_mul_pos_right hi₁ (inv_pos.mpr hn).le
  rw [mul_left_comm θ] at hi₂
  have hb := lt_of_mul_lt_mul_left hi₂ (inv_pos.mpr hn).le
  have hq : Continuous (fun q : Point k ↦ q - p) := continuous_id.sub continuous_const
  have hc : Continuous (fun q : Point k ↦ ⟪e,q - p⟫) := continuous_const.inner hq
  have hr : Continuous (fun q : Point k ↦ ‖Polar.project e (q - p)‖) :=
    (hq.sub (hc.smul continuous_const)).norm
  let W := {q : Point k | ⟪e,z i⟫ / 2 < ⟪e,q - p⟫} ∩
    ({q : Point k | ⟪e,q - p⟫ < θ} ∩ {q : Point k | ‖Polar.project e (q - p)‖ < θ * ⟪e,q - p⟫})
  have hopen : IsOpen W := (isOpen_lt continuous_const hc).inter
    ((isOpen_lt hc continuous_const).inter (isOpen_lt hr (continuous_const.mul hc)))
  obtain ⟨r,hr',hW⟩ := Metric.isOpen_iff.mp hopen (toEuclideanLin A (w i))
    ⟨half_lt_self ha,hi₃,hb⟩
  refine ⟨i,min r (⟪e,z i⟫ / 2),⟨lt_min hr' (half_pos ha),
    (min_le_right _ _).trans_lt ((half_lt_self ha).trans hi₃)⟩,?_⟩
  intro q h
  have hh := hW (show q ∈ Metric.ball _ r by
    rw [Metric.mem_ball,dist_eq_norm]; exact (lt_min_iff.mp h).1)
  exact ⟨(min_le_right _ _).trans_lt hh.1,hh.2⟩

#print axioms cone

end DefinableGradient.NormalChart.ExceptionalProfile
