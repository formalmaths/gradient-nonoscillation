module

public import DefinableGradient.FootMetric

/-! # The common open coefficient restriction -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk)

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:coeff), restrict to the half
ball and to gradient norm at most one. -/
theorem coefficient_base :
    ∃ V ∈ C.family, IsOpen V ∧ V ⊆ base C ∧
    ∀ y ∈ V, ‖C.P y‖ ≤ C.ε / 2 ∧ ‖fderiv ℝ C.a y‖ ≤ 1 := by
  have hp := half_pos C.flow.hε.1
  have hd := C.S.defSet_ball_preimage (Barrier.NoReturn.position C.toNormal).2 0 _ hp
  have hb : C.U ∩ C.P ⁻¹' Metric.ball 0 (C.ε / 2) ∈ C.family := by
    refine ⟨inter_subset_left,hd,C.time.upward (C.origin _ hp) ?_
      (fun _ h ↦ C.time.domain C.visits.1 h.1)⟩
    intro t ht
    refine ⟨ht.1,(C.tube.1 (C.coords _ ht.1).1).1,?_⟩
    change C.P (C.B t) ∈ Metric.ball 0 (C.ε / 2)
    rw [Metric.mem_ball,dist_eq_norm]
    exact ht.2
  obtain ⟨E,hE,he⟩ := C.toWidth.small_derivative _ one_pos
  have ht := C.toWidth.complete_family
  have hi := ht.interior_mem (ht.inter_mem (domain C).1 (ht.inter_mem hb hE))
  refine ⟨_,hi,isOpen_interior,fun _ hy ↦ (interior_subset hy).1,?_⟩
  intro y hy
  have hh := interior_subset hy
  have h : C.P y ∈ Metric.ball 0 (C.ε / 2) := hh.2.1.2
  rw [Metric.mem_ball,dist_zero_right] at h
  exact ⟨h.le,(he y hh.1.1 hh.2.2).trans_eq (mul_one _)⟩

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:coeff), simultaneous uniform
bound for all seven quantities on an open member of the family. -/
theorem coefficients :
    ∃ H : ℝ, 1 ≤ H ∧ ∃ V ∈ C.family, IsOpen V ∧ V ⊆ base C ∧ ∀ y ∈ V,
      ‖fderiv ℝ C.P y‖ + ‖C.N y‖ + ‖C.M (C.P y)‖ + ‖(C.M (C.P y))⁻¹‖ +
      ‖(C.g y)⁻¹‖ + ‖C.G y‖ + ‖(C.G y)⁻¹‖ ≤ H := by
  obtain ⟨V,hV,ho,hs,hb⟩ := coefficient_base C
  obtain ⟨A,hA,hf⟩ := Freezing.frame_bound C.toNormal
  obtain ⟨c,hc,hc'⟩ := BlockRanks.ReducedChart.half_ball_lower
    C.flow.hε.1 C.flow.continuousM C.flow.metric
  obtain ⟨B,hB⟩ := cramer_bound C.m hc (A ^ 3 + 1)
  refine ⟨max 1 (A + B + (A ^ 3 + 1) + B),le_max_left _ _,V,hV,ho,hs,?_⟩
  intro y hy
  obtain ⟨hp,ha⟩ := hb y hy
  have hu : y ∈ C.U := hV.1 hy
  have h₁ := hf y hu hp
  have h₂ := norm_nonneg (fderiv ℝ C.P y)
  have h₃ := norm_nonneg (C.N y)
  have h₄ := norm_nonneg (C.M (C.P y))
  have h₅ := norm_nonneg ((C.M (C.P y))⁻¹)
  have hg : ‖C.g y‖ ≤ A ^ 3 := by
    rw [C.metric _ hu]
    apply frame_pullback_upper (by linarith)
    · rw [FrameSmooth.jac_norm]
      linarith
    · linarith
  have hl (x : Point C.m) : c * ‖x‖ ^ 2 ≤ ⟪x, toEuclideanLin (C.g y) x⟫ := by
    rw [C.metric _ hu]
    have hz : C.P y ∈ Metric.closedBall 0 (C.ε / 2) := by
      rwa [Metric.mem_closedBall,dist_zero_right]
    exact frame_pullback_lower hc (position_lower C hu) (hc' _ hz) x
  obtain ⟨hG,hG'⟩ := metric_increment C hu ha
  have hG₁ := hG.trans (add_le_add hg le_rfl)
  have hig := (hB (C.g y) (by linarith) hl).2
  have hiG := (hB (C.G y) hG₁ (fun x ↦ (hl x).trans (hG' x))).2
  exact le_trans (by linarith only [h₁,hig,hG₁,hiG]) (le_max_right _ _)

#print axioms coefficient_base
#print axioms coefficients

end DefinableGradient.NormalChart.Foot
