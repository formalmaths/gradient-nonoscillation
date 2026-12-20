module

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

public import DefinableGradient.DiskMetricConcat
public import DefinableGradient.Semialgebraic

/-! # Regularity and lower speed of the radial block -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:source), the last block of j. -/
def radial : Point C.m → Point C.m :=
  Weight.extend (Weight.psi (q := ⟨C.m,C.positiveDim⟩) C.β)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:source), the radial block
is bounded and C² on E, by the explicit formula off zero. -/
theorem radial_data {E} (hE : E ∈ C.family) :
    Bornology.IsBounded (radial C '' E) ∧ C.S.DefMap E (radial C) ∧
      ContDiffOn ℝ 2 (radial C) E := by
  let m : ℕ+ := ⟨C.m,C.positiveDim⟩
  have hm : E ⊆ Weight.V m := by
    intro y hy
    change y ≠ 0
    rintro rfl
    exact C.avoidsOrigin (hE.1 hy)
  have hr : radial C = fun y ↦ ‖y‖ ^ ((C.β : ℝ) - 1) • y :=
    Weight.extend_psi (q := m) C.β
  refine ⟨?_,C.S.defMap_subset C.positiveDim C.positiveDim
    (Weight.psi_definable C.S m C.β C.flow.hβ) hE.2.1 hm,?_⟩
  · refine isBounded_iff_forall_norm_le.mpr ⟨1,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    have hp := C.position.1 (hE.1 hy)
    rw [Metric.mem_ball,dist_zero_right] at hp
    have hl : ‖y‖ ≤ ‖C.P y‖ := by
      rw [C.position.2 _ (hE.1 hy)]
      exact Fourth.norm_first _ _
    have hb : 0 < (C.β : ℝ) := by exact_mod_cast C.flow.hβ.1
    rw [hr]
    refine (Weight.psi_norm (q := m) C.β ⟨y,hm hy⟩).trans_le ?_
    exact Real.rpow_le_one (norm_nonneg y) (hl.trans (hp.le.trans C.flow.hε.2)) hb.le
  · rw [hr]
    intro y hy
    have hn : y ≠ 0 := hm hy
    have hc : ContDiffAt ℝ 2 (fun x : Point C.m ↦ ‖x‖) y := contDiffAt_norm ℝ hn
    exact ((hc.rpow_const_of_ne (norm_ne_zero_iff.mpr hn)).smul contDiffAt_id).contDiffWithinAt

/-- Lemma 3.16 (lem:disk-metric, eq:disk:source), the lower speed
estimate of Lemma 2.11 in ambient derivatives. -/
theorem radial_bound {y} (hy : y ∈ C.U) (c : Point C.m) :
    ‖y‖ ^ ((C.β : ℝ) - 1) * ‖c‖ ≤ (C.β : ℝ)⁻¹ * ‖fderiv ℝ (radial C) y c‖ := by
  let m : ℕ+ := ⟨C.m,C.positiveDim⟩
  have hn : y ∈ Weight.V m := by
    change y ≠ 0
    rintro rfl
    exact C.avoidsOrigin hy
  have ho : IsOpen (Weight.V m) := isOpen_ne_fun continuous_id continuous_const
  have hb : 0 < (C.β : ℝ) := by exact_mod_cast C.flow.hβ.1
  have h := (Weight.psi_speed (q := m) C.β C.flow.hβ ⟨y,hn⟩ c).1
  rw [fderivWithin_of_isOpen ho hn] at h
  rw [le_inv_mul_iff₀ hb,← mul_assoc]
  exact h

#print axioms radial
#print axioms radial_data
#print axioms radial_bound

end DefinableGradient.NormalChart.DiskMetric
