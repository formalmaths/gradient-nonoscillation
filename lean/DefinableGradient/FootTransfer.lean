module

public import DefinableGradient.FootUniformBase

/-! # Transfer through the shifted base -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ψ : Point C.m × Point C.k → Point C.m)

/-- Lemma 3.13 (nri:glorder:dual). Persistence
centered at the image foot brings the source back into the member on
which the uniform estimates hold. -/
theorem transfer {A} (hA : A ∈ C.family)
    (hfix : ∀ y ∈ A, ∀ z ∈ enlarged C,
      ‖phi C ψ (y, z) - y‖ < C.a y / 16 ∧
      ‖fderiv ℝ (fun x ↦ ell C ψ (x, C.a y • z)) y - ContinuousLinearMap.id ℝ _‖ < 1 / 2 ∧
      |1 - C.a y * (C.a (phi C ψ (y, z)))⁻¹| < 1 / 4)
    (hb :
    ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ E ∈ C.family, E ⊆ A ∧ ∀ y ∈ E, ∀ z ∈ C.D,
      (C.a y)⁻¹ * (‖phi C ψ (y, z) - y‖ + ‖fderiv ℝ (fun v ↦ phi C ψ (y, v)) z‖) +
      ‖fderiv ℝ (fun u ↦ phi C ψ (u, z)) y - 1‖ +
      |1 - C.a y * (C.a (phi C ψ (y, z)))⁻¹| ≤ ε) :
    ∀ E ∈ C.family, ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ O ∈ C.family,
      ∀ y ∈ A, ∀ z ∈ C.D, ∀ u ∈ O, ∀ v, theta C ψ (y, z) = (u, v) →
        y ∈ E ∧ (C.a u)⁻¹ * ‖y - u‖ + ‖z - (C.a u)⁻¹ • v‖ ≤ ε := by
  intro E hE ε hε
  let L := 2 + (C.K + 1)
  have hL : 1 < L := by unfold L; linarith [C.hK]
  have hL' := zero_lt_one.trans hL
  let t := ε / L
  have ht : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hε.1 hL',(div_lt_iff₀ hL').mpr (by linarith [hε.2])⟩
  obtain ⟨D,hD,_,hd⟩ := hb t ht
  obtain ⟨O,hO,ho⟩ := C.toWidth.persistence_original 1 zero_lt_one _
    (C.toWidth.complete_family.inter_mem hE hD)
  refine ⟨O,hO,?_⟩
  intro y hy z hz u hu v he
  have hu' : phi C ψ (y,z) = u := congrArg Prod.fst he
  have hv : C.a y • z = v := congrArg Prod.snd he
  subst u v
  let b := phi C ψ (y,z)
  have ha := C.width.2.1 _ (hA.1 hy)
  have hb' : 0 < C.a b := C.width.2.1 _ (hO.1 hu)
  have h := hfix y hy z (disk_subset C hz)
  have h₁ : C.a y * (C.a b)⁻¹ ≤ 2 := by
    change C.a y * (C.a (phi C ψ (y,z)))⁻¹ ≤ 2
    linarith [(abs_lt.mp h.2.2).1]
  have h₂ : C.a y ≤ 2 * C.a b := by
    rwa [← div_eq_mul_inv,div_le_iff₀ hb'] at h₁
  have hm : ‖b - y‖ < C.a y / 16 := h.1
  have hmem : y ∈ E ∩ D := by
    apply ho b hu
    rw [Metric.mem_closedBall,dist_comm,dist_eq_norm,one_mul]
    linarith
  refine ⟨hmem.1,?_⟩
  have h₃ := hd y hmem.2 z hz
  have hr : |1 - C.a y * (C.a b)⁻¹| ≤ t :=
    (le_add_of_nonneg_left (by positivity)).trans h₃
  have hs : (C.a y)⁻¹ * ‖b - y‖ ≤ t := by
    rw [mul_add] at h₃
    exact (le_add_of_nonneg_right (by positivity)).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans
        ((le_add_of_nonneg_right (abs_nonneg _)).trans h₃))
  have h₄ : (C.a b)⁻¹ * ‖y - b‖ ≤ 2 * t := by
    rw [norm_sub_rev]
    convert mul_le_mul h₁ hs (by positivity) zero_le_two using 1
    field_simp
  have h₅ : ‖z - (C.a b)⁻¹ • C.a y • z‖ ≤ t * (C.K + 1) := by
    rw [C.disk,Metric.mem_ball,dist_zero_right] at hz
    rw [smul_smul,mul_comm,show ∀ r : ℝ, z - r • z = (1 - r) • z from
      fun r ↦ by rw [sub_smul,one_smul]]
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hr hz.le (norm_nonneg _) ht.1.le
  refine (add_le_add h₄ h₅).trans_eq ?_
  calc
    _ = L * t := by unfold L; ring
    _ = ε := mul_div_cancel₀ _ hL'.ne'

#print axioms transfer

end DefinableGradient.NormalChart.Foot
