module

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

public import DefinableGradient.SphereFieldPacketDef
public import DefinableGradient.DiskMetricEstimate

/-! # Regularity and boundedness of the observation packet -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Comparison
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {n : ℕ} {u : Point n → Point (C.m + 1)} {z : Point n → Point C.k}
  {p : Point (C.m + 1) × Point C.k}

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-metric). The first
block is the smooth frame. The second block is smooth away from zero. -/
theorem packet_smooth : ContDiffOn ℝ 2 L.ψ C.polarDomain := by
  have hb : ContDiff ℝ 2 (fstCoord C.m 1) := (unpack _ _).contDiff.fst
  have hn := (FrameSmooth.pack _ _).contDiff.comp_contDiffOn
    ((C.smoothN.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp
      hb.contDiffOn (show MapsTo (fstCoord C.m 1) C.polarDomain C.U from fun _ h ↦ h.1))
  have hw : ContDiffOn ℝ 2 (fun y ↦ ‖y‖ ^ ((C.β : ℝ)-1) • y) C.polarDomain := by
    intro y hy
    have h := (radius_data C L).2.2.2 _ hy
    have hnorm : ContDiffAt ℝ 2 (fun x : Point (C.m + 1) ↦ ‖x‖) y := contDiffAt_norm ℝ h
    exact ((hnorm.rpow_const_of_ne (norm_ne_zero_iff.mpr h)).smul contDiffAt_id).contDiffWithinAt
  exact ((unpack _ _).symm.contDiff.comp_contDiffOn (hn.prodMk hw)).congr L.packet

/-- Lemma 4.7 (lem:sphere-field, it:sphere-data). Bound N by
the chart constant. The polar point has norm at most two because
the graph base and the radius both have norm at most one. -/
theorem packet_bound : Bornology.IsBounded (L.ψ '' smallDomain C) := by
  let F := FrameSmooth.pack (C.m + C.k.val) C.k.val
  refine isBounded_iff_forall_norm_le.mpr ⟨‖F‖ * C.H + 2 ^ (C.β : ℝ),?_⟩
  rintro _ ⟨y,hy,rfl⟩
  have h := hy.1
  have hb := h.1
  let b := fstCoord C.m 1 y
  have h₀ : 0 ≤ C.δ b := (C.distance b hb).1.1.le
  have hN : ‖C.N b‖ ≤ C.H := by
    have hle := C.chartBound b hb
    have hp : 0 ≤ C.δ b * (‖iteratedFDeriv ℝ 2 C.P b‖ + ‖fderiv ℝ C.N b‖) := by positivity
    linarith [norm_nonneg (C.g b),norm_nonneg (C.g b)⁻¹,norm_nonneg (fderiv ℝ C.P b)]
  have hP := C.position.1 hb
  rw [Metric.mem_ball,dist_zero_right] at hP
  have hb' : ‖b‖ ≤ 1 := by
    refine le_trans ?_ (hP.le.trans C.flow.hε.2)
    rw [C.position.2 _ hb]
    exact Fourth.norm_first _ _
  have hs : ‖singletonCoord (y (Fin.last C.m))‖ ≤ 1 := by
    change ‖Barrier.scalarIsometry (y (Fin.last C.m))‖ ≤ 1
    rw [Barrier.scalarIsometry.norm_map,Real.norm_of_nonneg (show 0 ≤ y _ from h.2.le)]
    exact hy.2.le
  have hy' : ‖y‖ ≤ 2 := by
    have he : concatenate b (singletonCoord (y (Fin.last C.m))) = y :=
      (splitHomeo C.m).apply_symm_apply y
    exact (congrArg norm he.symm).trans_le ((DiskMetric.cat_bound _ _).trans (by linarith))
  rw [L.packet _ h]
  apply (DiskMetric.cat_bound _ _).trans
  refine add_le_add ((F.le_opNorm _).trans (mul_le_mul_of_nonneg_left hN (norm_nonneg F))) ?_
  have hβ : 0 < (C.β : ℝ) := by exact_mod_cast C.flow.hβ.1
  exact (Weight.psi_norm (q := ⟨_,Nat.succ_pos _⟩) C.β
    ⟨y,(radius_data C L).2.2.2 _ h⟩).trans_le (Real.rpow_le_rpow (norm_nonneg _) hy' hβ.le)

#print axioms packet_smooth
#print axioms packet_bound

end DefinableGradient.Polar.Comparison
