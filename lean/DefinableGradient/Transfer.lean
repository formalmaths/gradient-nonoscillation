module

public import DefinableGradient.Visits
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Transfer of tests to a comparison disk -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Visits
open NormalChart Time

variable (C : DiskVisits)

/-- Lemma 3.39(i) (lem:s3-visits), the open visit times and smooth coordinates. -/
theorem disk_open :
    IsOpen C.times ∧ C.times ⊆ C.𝓙 ∧ ContDiffOn ℝ 1 (fun t ↦ (C.y t, C.z t)) C.times := by
  have hJ : C.times ⊆ C.J := C.domain.symm ▸ inter_subset_left
  have hm : MapsTo C.x C.times (C.Λ '' (C.W ×ˢ C.D)) := by
    intro t ht
    exact (show t ∈ C.J ∩ C.x ⁻¹' (C.Λ '' (C.W ×ˢ C.D)) from C.domain ▸ ht).2
  refine ⟨?_, ?_, ?_⟩
  · rw [C.domain]
    exact C.flow.path.continuousOn.isOpen_inter_preimage C.time.isOpen C.images.2
  · intro t ht
    rw [C.visits.2]
    refine ⟨hJ ht, ?_⟩
    change C.x t ∈ C.V
    obtain ⟨p, hp, he⟩ := hm ht
    rw [← he, C.physical hp]
    exact C.chart.2.2.1 (C.lift.2.1 hp)
  · exact (((C.inverse.2.2.2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp
      (C.flow.path.mono hJ) hm)).congr fun t ht ↦ (C.coordinates t ht).2

/-- Lemma 3.39(ii) (lem:s3-visits), the three coordinate and energy identities. -/
theorem disk_identities (t : ℝ) (ht : t ∈ C.times) :
    C.Λ (C.y t, C.z t) = C.x t ∧ C.B t = C.b (C.y t, C.z t) ∧
      C.n t = C.a (C.y t) • C.z t ∧ C.energyAt t = C.H (C.y t, C.z t) := by
  have hj : t ∈ C.J ∩ C.x ⁻¹' (C.Λ '' (C.W ×ˢ C.D)) := C.domain ▸ ht
  obtain ⟨hp, he⟩ := C.coordinates t ht
  have hl : C.Λ (C.y t, C.z t) = C.x t := by
    obtain ⟨p, hp', he'⟩ := hj.2
    rw [he, ← he', C.inverse.2.1 hp']
  have heq := (C.coords t ((disk_open C).2.1 ht)).2
  rw [← hl, C.physical hp, Function.comp_apply, C.chart.2.2.2.2.1 (C.lift.2.1 hp),
    (C.lift.2.2 _ hp.1 _ hp.2).2] at heq
  have ho : (C.y t, C.z t) ∈ C.𝓞 := by
    rw [C.admissible]
    exact ⟨hp, show C.Λ (C.y t, C.z t) ∈ C.Ω by rw [hl]; exact C.flow.range hj.1⟩
  refine ⟨hl, congrArg Prod.fst heq, congrArg Prod.snd heq, ?_⟩
  rw [C.energy ho, Function.comp_apply, hl]
  rfl

/-- Lemma 3.39(ii) (lem:s3-visits), velocity from the chain rule. -/
theorem disk_velocity (t : ℝ) (ht : t ∈ C.times) :
    fderiv ℝ C.Λ (C.y t, C.z t) (deriv C.y t, deriv C.z t) = C.X (C.x t) := by
  have hd : ContDiffOn ℝ 1 C.Λ (C.W ×ˢ C.D) := by
    have ha : ContDiffOn ℝ 1 (fun p : Point C.m × Point C.k ↦ C.a p.1) (C.W ×ˢ C.D) :=
      (C.width.1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).comp contDiffOn_fst
        (fun _ hp ↦ C.baseW.1.1 hp.1)
    have hθ : ContDiffOn ℝ 1 C.θ (C.W ×ˢ C.D) :=
      ((C.foot.1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).prodMk
        (ha.smul contDiffOn_snd)).congr fun p hp ↦ (C.lift.2.2 _ hp.1 _ hp.2).2
    exact (C.chart.1.comp hθ C.lift.2.1).congr fun _ hp ↦ C.physical hp
  have hopen : IsOpen (C.W ×ˢ C.D) := by rw [C.disk]; exact C.baseW.2.prod Metric.isOpen_ball
  have hp := (C.coordinates t ht).1
  have hΛ := ((hd.differentiableOn one_ne_zero) _ hp).differentiableAt (hopen.mem_nhds hp)
  obtain ⟨ho, hs, hc⟩ := disk_open C
  have hy : DifferentiableAt ℝ C.y t :=
    ((hc.fst.differentiableOn one_ne_zero) t ht).differentiableAt (ho.mem_nhds ht)
  have hz : DifferentiableAt ℝ C.z t :=
    ((hc.snd.differentiableOn one_ne_zero) t ht).differentiableAt (ho.mem_nhds ht)
  have hpz : HasDerivAt (fun s ↦ (C.y s, C.z s)) (deriv C.y t, deriv C.z t) t :=
    HasDerivAt.prodMk hy.hasDerivAt hz.hasDerivAt
  have h := HasFDerivAt.comp_hasDerivAt (f := fun s ↦ (C.y s, C.z s)) t hΛ.hasFDerivAt hpz
  refine (HasDerivAt.congr_of_eventuallyEq h ?_).unique
    (C.flow.flow t (C.time.domain C.visits.1 (hs ht)))
  filter_upwards [ho.mem_nhds ht] with s hs'
  exact (disk_identities C s hs').1.symm

/-- Lemma 3.39(iii) (lem:s3-visits), sign and anchoring at a boundary visit. -/
theorem disk_boundary (t : ℝ) (ht : t ∈ C.times) (he : C.ρ t = C.a (C.B t)) :
    C.y t = C.B t ∧ ‖C.z t‖ = 1 := by
  obtain ⟨_, hb, hn, _⟩ := disk_identities C t ht
  have hp := (C.coordinates t ht).1
  have ha := C.anchor _ hp.1 _ hp.2
  rw [(C.radii.2.2 _ ((disk_open C).2.1 ht)).2, hn, norm_smul,
    Real.norm_of_nonneg (C.width.2.1 _ (C.baseW.1.1 hp.1)).le, hb] at he
  have h1 : ‖C.z t‖ = 1 :=
    sub_eq_zero.mp (sign_eq_zero_iff.mp (ha.2.symm.trans
      (sign_eq_zero_iff.mpr (sub_eq_zero.mpr he))))
  exact ⟨(hb.trans (ha.1 h1)).symm, h1⟩

#print axioms disk_open
#print axioms disk_identities
#print axioms disk_velocity
#print axioms disk_boundary

/-- Lemma 3.39(iv) (lem:s3-visits), the late set on which the normal
profile disk is covered by the anchored chart. -/
theorem disk_cover :
    ∃ D ∈ C.𝓓, D ⊆ C.𝓙 ∧ {t ∈ D | ‖profile C.toWidth t‖ ≤ C.K} ⊆ C.times := by
  obtain ⟨E, hE, hc⟩ := C.cover
  refine ⟨_, hE.2.2, inter_subset_left, ?_⟩
  rintro t ⟨⟨ht, hb⟩, hu⟩
  have ha := C.width.2.1 (C.B t) (hE.1 hb)
  change ‖(C.a (C.B t))⁻¹ • C.n t‖ ≤ C.K at hu
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le, inv_mul_le_iff₀ ha, mul_comm] at hu
  obtain ⟨p, hp, he⟩ := hc _ hb _ hu
  rw [C.domain]
  refine ⟨C.time.domain C.visits.1 ht, p, hp, ?_⟩
  rw [C.physical hp, Function.comp_apply, he, (C.coords t ht).2]
  exact C.chart.2.2.2.2.2 (show t ∈ C.J ∩ C.x ⁻¹' C.V from C.visits.2 ▸ ht).2

/-- Lemma 3.39(iv) (lem:s3-visits), transfer the base test and compare
the two profiles on the intersection of the two late sets. -/
theorem disk_inclusion (O : Set (Point C.m)) (hO : O ∈ C.family) (τ : ℝ)
    (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    ∃ B ∈ C.𝓓, B ⊆ C.𝓙 ∧
      {t ∈ B | ‖profile C.toWidth t‖ ≤ C.K - τ} ⊆ C.Ldisk ∧
      B ∩ C.times ⊆ {t ∈ C.times | C.y t ∈ O ∧ ‖profile C.toWidth t - C.z t‖ ≤ τ} := by
  obtain ⟨D, hD, hsub, hc⟩ := disk_cover C
  obtain ⟨E, hE, he⟩ := C.transfer O hO τ hτ
  let B := D ∩ (C.𝓙 ∩ C.B ⁻¹' E)
  have htest : B ∩ C.times ⊆ {t ∈ C.times | C.y t ∈ O ∧ ‖profile C.toWidth t - C.z t‖ ≤ τ} := by
    rintro t ⟨⟨_, _, hb⟩, ht⟩
    have hp := (C.coordinates t ht).1
    obtain ⟨_, heq, hn, _⟩ := disk_identities C t ht
    change C.B t ∈ E at hb
    rw [heq] at hb
    obtain ⟨hy, hclose⟩ := he _ hp.1 _ hp.2 hb
    refine ⟨ht, hy, ?_⟩
    change ‖(C.a (C.B t))⁻¹ • C.n t - C.z t‖ ≤ τ
    rw [heq, hn, smul_smul, norm_sub_rev]
    exact (le_add_of_nonneg_left
      (mul_nonneg (inv_nonneg.mpr (C.width.2.1 _ (hE.1 hb)).le) (norm_nonneg _))).trans hclose
  refine ⟨B, C.time.inter hD hE.2.2, inter_subset_left.trans hsub, ?_, htest⟩
  rintro t ⟨ht, hu⟩
  have hm := hc (show t ∈ {t ∈ D | ‖profile C.toWidth t‖ ≤ C.K} from
    ⟨ht.1, hu.trans (sub_le_self _ hτ.1.le)⟩)
  have hclose := (htest ⟨ht, hm⟩).2.2
  rw [C.inDisk, C.closedDisk]
  refine ⟨hm, Metric.mem_closedBall.mpr ?_⟩
  rw [dist_zero_right]
  have htriangle := norm_sub_norm_le (C.z t) (profile C.toWidth t)
  rw [norm_sub_rev] at htriangle
  linarith

/-- Lemma 3.39 (lem:s3-visits), all four parts. -/
theorem transfer : TransferStatement := by
  intro V
  exact ⟨disk_open V, fun t ht ↦ ⟨disk_velocity V t ht, (disk_identities V t ht).2.2.2⟩,
    disk_boundary V, disk_inclusion V⟩

#print axioms disk_cover
#print axioms disk_inclusion
#print axioms transfer

end DefinableGradient.Visits
