module

public import DefinableGradient.ReturnDiskComparison

/-! # The debit on the final open base -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.DiskWork
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

open Visits Visits.DiskWork
variable (C : DiskVisits) {W E U : Set (Point C.m)} {q p : ℕ+}
    {Z : Point C.m → Point q} {ψ : Point C.m → Point p}
    {κ ε K : ℝ} {y : Point C.m} {R : ℝ} {O : Set (Point C.m × ℝ)}
    {L : Point C.m × ℝ → Mat (C.m + 1)}
local notation "𝓘" => Icc (1 / 2 : ℝ) 1
local notation "b₀" => diskFoot C.toAnchored
local notation "u₀" => (fun x : Point C.m × ℝ ↦ (C.a (Prod.fst x))⁻¹ * Prod.snd x)
local notation "B₀" => Set.ofPred (fun z ↦ z ∈ O ∧ u₀ z ∈ Icc (3 / 5) (9 / 10))

/-- Lemma 6.5 (lem:return-work, eq:return-selector). The diameter
used in the work-length bound for the unit disk. -/
theorem disk_diam (hK : C.K = 1) : Metric.diam C.Sdisk = 2 := by
  have : Nonempty (Fin C.k.val) := ⟨⟨0, C.k.pos⟩⟩
  rw [C.closedDisk, hK, Metric.diam_closedBall_eq _ zero_le_one, mul_one]

#print axioms disk_diam

/-- Lemma 6.5 (lem:return-work, eq:return-debit). Apply the toll to
the restricted observation. The scalar modulus has at most the
diameter of the original profile by the reverse triangle inequality. -/
theorem debit {A G : Set (Point C.m)} {w : Point C.m × ℝ → ℝ}
    {l : Point C.m → Point p} (hp : previous C.toWidth) (hr : 0 < R)
    (hG : G ∈ C.family) (ho : IsOpen G) (hs : G ⊆ C.W) (hg : G ⊆ A)
    (hl : ContDiffOn ℝ 2 l A) (hb : Bornology.IsBounded (l '' A)) (hd : C.S.DefMap A l)
    (h : ∀ τ : ℝ, 0 < τ → ∃ B ∈ C.𝓓,
      ∀ s ∈ C.Ldisk ∩ C.y ⁻¹' A, ∀ t ∈ C.Ldisk ∩ C.y ⁻¹' A, s ≤ t →
      Icc s t ⊆ (C.Ldisk ∩ C.y ⁻¹' A) ∩ B →
      w (C.y t, C.energyAt t) - w (C.y s, C.energyAt s) ≤ min τ
        (R * (∫ v in s..t, ‖fderiv ℝ l (C.y v) (deriv C.y v)‖) -
          (16 : ℝ)⁻¹ * (∫ v in s..t, ‖deriv C.z v‖))) :
    ∃ B ∈ C.𝓓, B ∩ C.Ldisk ⊆ C.times ∩ C.y ⁻¹' G ∧
      ∀ s ∈ B ∩ C.Ldisk, ∀ t ∈ B ∩ C.Ldisk, s ≤ t → Icc s t ⊆ B ∩ C.Ldisk →
        w (C.y t, C.energyAt t) - w (C.y s, C.energyAt s) ≤ 1 / 512 -
          (16 : ℝ)⁻¹ * Metric.diam ((fun r ↦ ‖Visits.profile C.toWidth r‖) '' Icc s t) := by
  have hd' := C.S.defMap_subset C.positiveDim p.pos hd hG.2.1 hg
  have hdia := diameter C (w := w) hp hr hG ho hs (hl.mono hg) (hb.subset (image_mono hg)) hd'
  have hr' : C.Ldisk ∩ C.y ⁻¹' G ⊆ C.Ldisk ∩ C.y ⁻¹' A :=
    inter_subset_inter_right _ (preimage_mono hg)
  obtain ⟨B, hB, hsub, hinc⟩ := hdia (by
    intro τ hτ
    obtain ⟨B, hB, hi⟩ := h τ hτ
    exact ⟨B, hB, fun s hs t ht hst hI ↦ hi s (hr' hs) t (hr' ht) hst
      (hI.trans (inter_subset_inter_left _ hr'))⟩) (1/512) (by norm_num)
  refine ⟨B, hB, hsub, ?_⟩
  intro s h₁ t h₂ hst hi
  have hu : Icc s t ⊆ C.𝓙 := fun _ h ↦ (disk_open C).2.1 (hsub (hi h)).1
  have hb' := (isCompact_Icc.image_of_continuousOn (Cost.profile_continuous C.toWidth hu)).isBounded
  have hn := lipschitzWith_one_norm.diam_image_le _ hb'
  rw [image_image, NNReal.coe_one, one_mul] at hn
  exact (hinc s h₁ t h₂ hst hi).trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (hn.trans (le_max_left _ _)) (by norm_num)) _)

#print axioms debit

end DefinableGradient.Return.DiskWork
