module

public import DefinableGradient.ReturnDiskFootData
import Mathlib.Tactic.Linarith

/-! # Lemma 6.5 (lem:return-work), the transverse and radial foot estimates -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.DiskWork
open Filter Topology MeasureTheory OMinimal Formula Minimum WithLp NormalChart

variable (C : Anchored) {W : Set (Point C.m)} {q : ℕ} {Z : Point C.m → Point q}
    {y : Point C.m} {R ε : ℝ}

/-- Lemma 6.5 (lem:return-work), eq:return-foot-estimate. Restrict the
change-of-base root to the disk branch using the singleton equation. -/
theorem foot_estimate (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ A ∈ C.family, A ⊆ C.W ∧ ∀ y ∈ A, ∀ z ∈ C.D,
      (C.a y)⁻¹ * ‖fderiv ℝ (fun v ↦ C.b (y,v)) z‖ +
        |1 - C.a y * (C.a (C.b (y,z)))⁻¹| ≤ ε := by
  let ι := fun p : Point C.m × Point C.k × Point C.m ↦
    (p.1,C.a p.1,gradient C.a p.1,p.2.1,p.2.2)
  obtain ⟨_,_,V,hV,ho,φ,θ,Λ,h⟩ :=
    change_base_original C.toDisk ι (fun _ _ _ _ _ ↦ rfl)
  obtain ⟨_,_,_,hr,_,_,_,_,_,_,_,_,he,_⟩ := h
  obtain ⟨hI,hi⟩ := DiskMetric.same_root C hV ho (φ := φ) hr
  obtain ⟨F,hF,_,hf⟩ := he ε hε
  refine ⟨_,C.toWidth.complete_family.inter_mem hI hF,
    inter_subset_left.trans inter_subset_left,?_⟩
  rintro y ⟨hy,hy'⟩ z hz
  obtain ⟨hv,_,_,hd⟩ := hi y hy z hz
  rw [hv,hd]
  have hp := C.width.2.1 _ (hI.1 hy)
  exact le_trans (add_le_add_left ((mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (norm_nonneg _)) (inv_nonneg.mpr hp.le)).trans
    (le_add_of_nonneg_right (norm_nonneg _))) _) (hf y hy' z hz)

#print axioms foot_estimate

/-- Lemma 6.5 (lem:return-work), the radial partial of the foot
is the transverse derivative applied to the axis vector. -/
theorem foot_radial (hy : y ∈ C.W) (hr : R ∈ C.I) :
    HasDerivAt (fun s ↦ diskFoot C (y,s))
      (fderiv ℝ (fun v ↦ C.b (y,v)) (R • C.e) C.e) R := by
  have ho : IsOpen C.D := by rw [C.disk]; exact Metric.isOpen_ball
  have hd := (C.foot.1.contDiffAt ((C.baseW.2.prod ho).mem_nhds
    (show (y,R • C.e) ∈ C.W ×ˢ C.D from ⟨hy,DiskRows.in_disk C hr⟩))).differentiableAt
      (by decide)
  have hv : DifferentiableAt ℝ (fun v ↦ C.b (y,v)) (R • C.e) :=
    hd.comp _ ((differentiableAt_const y).prodMk differentiableAt_id)
  have h : HasDerivAt (fun s : ℝ ↦ s • C.e) C.e R := by
    simpa using (hasDerivAt_id' R).smul_const C.e
  exact hv.hasFDerivAt.comp_hasDerivAt R h

#print axioms foot_radial

/-- Lemma 6.5 (lem:return-work), the open member 𝒢 before eq:return-foot
obtained by persistence on the one-width closed ball. -/
theorem foot_domain (hW : W ∈ C.family) :
    ∃ G ∈ C.family, IsOpen G ∧ G ⊆ C.W ∧
      G ×ˢ Icc (1 / 2 : ℝ) 1 ⊆ extraDomain C W := by
  obtain ⟨V,hV,hv⟩ := C.toWidth.persistence_original 1 one_pos W hW
  have hf := C.toWidth.complete_family
  refine ⟨_,hf.interior_mem (hf.inter_mem C.baseW.1 hV),isOpen_interior,
    interior_subset.trans inter_subset_left,?_⟩
  rintro ⟨y,R⟩ ⟨hy,hR⟩
  obtain ⟨hy₁,hy₂⟩ := interior_subset hy
  have hr := radius_mem C hR
  exact ⟨⟨hy₁,hr⟩,hv _ hy₂ (foot_ball C hy₁ hr).2⟩

#print axioms foot_domain

/-- Lemma 6.5 (lem:return-work), eq:return-foot. Uniform smallness
of the rescaled radial partial and the width ratio error. -/
theorem foot_small (Z : Point C.m → Point q) (hε : 0 < ε) :
    ∃ V ∈ C.family, V ⊆ C.W ∧ ∀ y ∈ V, ∀ R ∈ Icc (1 / 2 : ℝ) 1,
      (C.a y)⁻¹ * ‖deriv (fun s ↦ diskFoot C (y,s)) R‖ +
        |extra C Z (y,R) (Fin.last q) - 1| ≤ ε := by
  obtain ⟨V,hV,hs,h⟩ := foot_estimate C (ε := min ε (1 / 2))
    ⟨by positivity,(min_le_right _ _).trans_lt (by norm_num)⟩
  refine ⟨V,hV,hs,fun y hy R hr ↦ ?_⟩
  have hi := radius_mem C hr
  have ha := C.width.2.1 _ (hV.1 hy)
  have hu := (fderiv ℝ (fun v ↦ C.b (y,v)) (R • C.e)).le_opNorm C.e
  rw [Foot.axis_norm C.toDisk,mul_one] at hu
  rw [(foot_radial C (hs hy) hi).deriv,extra_last,abs_sub_comm]
  exact (add_le_add_left (mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr ha.le)) _).trans
    ((h y hy _ (DiskRows.in_disk C hi)).trans (min_le_left _ _))

#print axioms foot_small

end DefinableGradient.Return.DiskWork

