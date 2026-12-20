module

public import DefinableGradient.FootRatio

/-! # Uniform collar and width on a ball -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk)

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:reserve).
Use Lemma 3.8 for a ball of radius one width and the relative variation
of the width. The two applications use L = K+1 and L = K. -/
theorem reserve_ball {Y} (hY : Y ∈ C.family) {L : ℝ} (hL : 0 < L) :
    ∃ E ∈ C.family, E ⊆ Y ∧ ∀ y ∈ E, ∀ u : Point C.m, ‖u - y‖ ≤ C.a y →
      u ∈ Y ∧ L * C.a y < (L + 1) * C.a u := by
  have hl : 0 < L + 1 := by positivity
  obtain ⟨A,hA,ha⟩ := C.toWidth.persistence_original 1 zero_lt_one Y hY
  obtain ⟨B,hB,hb⟩ := C.toWidth.width_control zero_lt_one
    (by positivity : 0 < (1/2) / (L + 1))
  have hf := C.toWidth.complete_family
  refine ⟨_,hf.inter_mem hY (hf.inter_mem hA hB),inter_subset_left,?_⟩
  rintro y ⟨hy,hy₁,hy₂⟩ u hu
  have hu' : u ∈ Metric.closedBall y (1 * C.a y) := by
    rwa [Metric.mem_closedBall,dist_eq_norm,one_mul]
  have h := (abs_le.mp (hb y hy₂ u hu').2.1).1
  have h' := mul_le_mul_of_nonneg_left h hl.le
  rw [mul_neg,← mul_assoc,mul_div_cancel₀ _ hl.ne'] at h'
  exact ⟨ha y hy₁ hu',by linarith [C.width.2.1 y (hY.1 hy)]⟩

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:reserve), reserve enough
collar after moving the center by at most one width. -/
theorem reserve_collar :
    ∃ E ∈ C.family, ∀ y ∈ E, ∀ u ∈ C.U, ‖u - y‖ ≤ C.a y → ∀ z ∈ C.D,
      (u, C.a y • z) ∈ C.T := by
  have hη := C.collar.2.1.1
  have hK := zero_lt_one.trans_le C.hK
  have hU : C.U ∈ C.family := by
    refine ⟨Subset.rfl,C.base.2,C.time.upward C.visits.1 ?_
      (fun _ ht ↦ C.time.domain C.visits.1 ht.1)⟩
    exact fun t ht ↦ ⟨ht,(C.tube.1 (C.coords t ht).1).1⟩
  obtain ⟨hE,_⟩ := C.toWidth.cleared_balls
    (by positivity : 0 < 1 + (C.K + 1)/C.η) hU
  refine ⟨_,hE,?_⟩
  rintro y ⟨hy,h⟩ u hu hd z hz
  have ha := C.width.2.1 y hy
  have hδ := Metric.infDist_le_infDist_add_dist (x := y) (y := u) (s := C.Uᶜ)
  rw [← (C.collar.1 _ hy).2,← (C.collar.1 _ hu).2,dist_comm,dist_eq_norm] at hδ
  rw [← (C.toNormal.distance_frontier C.avoidsOrigin C.collar hy).1,add_mul,one_mul] at h
  have hh : (C.K + 1)/C.η * C.a y < C.δ u := by linarith
  rw [div_mul_eq_mul_div,div_lt_iff₀ hη,mul_comm _ C.η] at hh
  apply C.collar.2.2 _ hu
  rw [C.disk,Metric.mem_ball,dist_zero_right] at hz
  rw [norm_smul,Real.norm_of_nonneg ha.le,mul_comm]
  exact (mul_lt_mul_of_pos_right hz ha).trans hh

#print axioms reserve_ball
#print axioms reserve_collar

end DefinableGradient.NormalChart.Foot
