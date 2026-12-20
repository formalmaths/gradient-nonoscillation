module

public import DefinableGradient.ReturnExclusionRootExcursion
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), coordinates and the radial slice on the two legs -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data)

variable (D : DiskVisits)
local notation "𝔸" => Icc (1 / 2 : ℝ) 1

/-- Proposition 6.8 (prop:return), eq:return-leg-slice. Recover the
polar point from the disk chart at every visit in the annulus,
using that the foot depends only on the angular norm. -/
theorem visit_placement (ha : ∀ y ∈ D.W, ∀ z ∈ D.D, D.b (y, z) = D.b (y, ‖z‖ • D.e))
    {t : ℝ} (ht : t ∈ D.times) (hr : ‖D.z t‖ ∈ 𝔸) :
    Cap.pair (D.B t, D.ρ t) = Cap.pair (D.ζ (D.y t, ‖D.z t‖)) := by
  have hy := (D.coordinates t ht).1
  have hi : ‖D.z t‖ ∈ D.I := by
    rw [D.interval]
    exact ⟨by linarith [D.hK,hr.1],by linarith [D.hK,hr.2]⟩
  obtain ⟨_,hb,hn,_⟩ := disk_identities D t ht
  have hp := D.width.2.1 _ (D.baseW.1.1 hy.1)
  rw [D.radial.2 _ hy.1 _ hi,hb,ha _ hy.1 _ hy.2,
    (D.radii.2.2 _ ((disk_open D).2.1 ht)).2,hn,norm_smul,Real.norm_of_nonneg hp.le]

#print axioms visit_placement

/-- Proposition 6.8 (prop:return). Restrict the
continuous coordinates to the positive visits in G. Transfer each
original base test by its trace on the width domain. The comparison
of radii gives the strict lower endpoint 3/8 in eq:return-leg-slice.
The positive times T may be taken on the original chart, since they
contain the positive times on the restricted chart. -/
theorem leg_slice (hk : D.K = 1)
    (ha : ∀ y ∈ D.W, ∀ z ∈ D.D, D.b (y, z) = D.b (y, ‖z‖ • D.e))
    {G T : Set ℝ} (ht : D.𝓙 ∩ D.ρ ⁻¹' Ioi 0 ⊆ T)
    {W : Set (Point D.m)} (hG : G ⊆ D.𝓙)
    (hg : G ∩ (fun t ↦ ‖profile D.toWidth t‖) ⁻¹' Icc 0 1 ⊆ D.Ldisk ∩ D.y ⁻¹' W)
    (hr : ∀ t ∈ G ∩ (fun t ↦ ‖profile D.toWidth t‖) ⁻¹' Icc 0 1,
      |‖D.z t‖ - ‖profile D.toWidth t‖| < 1 / 16) :
    let u := fun t ↦ ‖profile D.toWidth t‖
    let V := D.Ldisk ∩ T ∩ G
    G ∩ u ⁻¹' Icc (1 / 8) 1 ⊆ V ∧
    ContinuousOn D.y V ∧ MapsTo D.y V W ∧
    ContinuousOn (fun t ↦ ‖D.z t‖) V ∧ MapsTo (fun t ↦ ‖D.z t‖) V (Icc 0 1) ∧
    (∀ E : Set (Point D.m), E ∩ D.U ∈ D.family →
      (V ∩ D.y ⁻¹' E) ∪ (D.J \ V) ∈ D.𝓓) ∧
    ∀ t ∈ V, ‖D.z t‖ ∈ 𝔸 →
      Cap.pair (D.B t, D.ρ t) = Cap.pair (D.ζ (D.y t, ‖D.z t‖)) ∧ 3 / 8 < u t ∧ u t ≤ 1 := by
  intro u V
  obtain ⟨hc,hz,hL,htr⟩ := continuous_visits D hk
  have hv : V ⊆ D.Ldisk := fun _ h ↦ h.1.1
  have hs : V ⊆ D.times := by
    apply hv.trans
    rw [D.inDisk]
    exact inter_subset_left
  have hsub : V ⊆ G ∩ u ⁻¹' Icc 0 1 := fun _ h ↦ ⟨h.2,(hL (hv h)).2⟩
  refine ⟨?_,hc.mono hs,fun _ h ↦ (hg (hsub h)).2,hz.mono hs,?_,?_,?_⟩
  · intro t h
    have hul : 1/8 ≤ ‖profile D.toWidth t‖ := h.2.1
    have hpos := D.width.2.1 _ (D.tube.1 (D.coords t (hG h.1)).1).1
    rw [time_profile D (hG h.1),le_inv_mul_iff₀ hpos] at hul
    exact ⟨⟨(hg ⟨h.1,norm_nonneg _,h.2.2⟩).1,ht ⟨hG h.1,lt_of_lt_of_le (by positivity) hul⟩⟩,h.1⟩
  · intro t h
    have hl := hv h
    rw [D.inDisk,D.closedDisk,hk] at hl
    exact ⟨norm_nonneg _,by simpa only [mem_preimage,Metric.mem_closedBall,dist_zero_right] using
      hl.2⟩
  · intro E hE
    obtain ⟨A,hA,hinc⟩ := htr _ hE
    apply D.time.upward hA
    · intro t h
      by_cases hm : t ∈ V
      · exact Or.inl ⟨hm,hinc ⟨h,hv hm⟩⟩
      exact Or.inr ⟨D.time.domain hA h,hm⟩
    exact union_subset (fun _ h ↦ D.time.domain D.visits.1 (hG h.1.2)) sdiff_subset
  · intro t h hR
    refine ⟨visit_placement D ha (hs h) hR,?_,(hsub h).2.2⟩
    change 3/8 < ‖profile D.toWidth t‖
    linarith [hR.1,(abs_lt.mp (hr t (hsub h))).2]

#print axioms leg_slice

end DefinableGradient.Polar.Exclusion
