module

public import DefinableGradient.ReturnExclusionRootVisits
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), the time filter and the two radii -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data)

variable (D : DiskVisits)

/-- Proposition 6.8 (prop:return), eq:return-time-radius. Use the
closed-disk inverse at tolerance 1/32, pull its base test back by B,
and compare the two norms. At the unit boundary the sign identity
gives equality. -/
theorem time_radius (hk : D.K = 1)
    {U₁ U₂ : Set ℝ} (h₁ : U₁ ∈ D.𝓓) (h₂ : U₂ ∈ D.𝓓) (hs : U₁ ⊆ D.𝓙)
    {W : Set (Point D.m)} (hW : W ∈ D.family)
    (hU : U₂ ∩ D.Ldisk ⊆ D.times ∩ D.y ⁻¹' W) :
    let u := fun t ↦ ‖profile D.toWidth t‖
    ∃ G ∈ D.𝓓, G ⊆ U₁ ∩ U₂ ∧ G ∩ u ⁻¹' Icc 0 1 ⊆ D.Ldisk ∩ D.y ⁻¹' W ∧
      ∀ t ∈ G ∩ u ⁻¹' Icc 0 1, |‖D.z t‖ - u t| < 1 / 16 ∧ (u t = 1 → ‖D.z t‖ = 1) := by
  intro u
  obtain ⟨O,hO,htr⟩ := (inverted D.toAnchored).2 W hW (1/32) (by constructor <;> norm_num)
  let G := (U₁ ∩ U₂) ∩ (D.𝓙 ∩ D.B ⁻¹' O)
  have hG : G ∈ D.𝓓 := D.time.inter (D.time.inter h₁ h₂) hO.2.2
  have h (t) (ht : t ∈ G ∩ u ⁻¹' Icc (0 : ℝ) 1) :
      t ∈ D.Ldisk ∧ ‖D.z t - profile D.toWidth t‖ ≤ 1/32 := by
    have hj := hs ht.1.1.1
    have hp := D.width.2.1 _ (hO.1 ht.1.2.2)
    have hz : profile D.toWidth t ∈ Metric.closedBall 0 1 := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact ht.2.2
    obtain ⟨him,hmem⟩ := htr _ ht.1.2.2 _ hz
    have hn : D.a (D.B t) • profile D.toWidth t = D.n t :=
      smul_inv_smul₀ hp.ne' _
    rw [hn] at him hmem
    have htimes : t ∈ D.times := by
      rw [(chart_visits D).1]
      have htv : t ∈ D.J ∩ D.x ⁻¹' D.V := D.visits.2 ▸ hj
      refine ⟨htv.1,(D.B t,D.n t),?_,?_⟩
      · refine image_mono (Set.prod_mono Subset.rfl ?_) him
        intro z h
        rw [D.disk,Metric.mem_ball,dist_zero_right,hk]
        rw [Metric.mem_closedBall,dist_zero_right] at h
        linarith
      · rw [(D.coords t hj).2,D.chart.2.2.2.2.2 htv.2]
    rw [(D.coords t hj).2,← (chart_visits D).2 t htimes] at hmem
    rw [D.inDisk,D.closedDisk,hk]
    exact ⟨⟨htimes,hmem.2.1⟩,hmem.2.2⟩
  refine ⟨G,hG,inter_subset_left,?_,?_⟩
  · exact fun t ht ↦ ⟨(h t ht).1,(hU ⟨ht.1.1.2,(h t ht).1⟩).2⟩
  · intro t ht
    obtain ⟨hL,hz⟩ := h t ht
    refine ⟨lt_of_le_of_lt ((abs_norm_sub_norm_le _ _).trans hz) (by norm_num),?_⟩
    intro hu
    have hj := hs ht.1.1.1
    have hp := D.width.2.1 _ (hO.1 ht.1.2.2)
    have he : (D.a (D.B t))⁻¹ * D.ρ t = 1 := (time_profile D hj).symm.trans hu
    rw [inv_mul_eq_one₀ hp.ne'] at he
    rw [D.inDisk] at hL
    exact (disk_boundary D t hL.1 he.symm).2

#print axioms time_radius

end DefinableGradient.Polar.Exclusion
