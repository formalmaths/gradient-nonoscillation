module

public import DefinableGradient.FootHessian

/-! # Simultaneous control on one-width balls -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk)

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:small), a displacement in
the closed unit ball stays within one width. -/
theorem shift_mem {y} (hy : y ∈ C.U) {s} (hs : s ∈ closedUnit C) :
    shift C y s ∈ Metric.closedBall y (C.a y) := by
  have ha := C.width.2.1 _ hy
  have hh : ‖s‖ ≤ 1 := by simpa only [closedUnit,Metric.mem_closedBall,dist_zero_right] using hs
  rw [Metric.mem_closedBall,dist_eq_norm,shift,add_sub_cancel_left,norm_smul,
    Real.norm_eq_abs,abs_of_pos ha]
  exact mul_le_of_le_one_right ha.le hh

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:small), all seven terms on one
member of the family for all unit displacements at once. -/
theorem small {V : Set (Point C.m)} (hv : V ∈ C.family) (ho : IsOpen V)
    {H : ℝ} (hb : ∀ y ∈ V,
      ‖fderiv ℝ C.P y‖ + ‖C.N y‖ + ‖C.M (C.P y)‖ + ‖(C.M (C.P y))⁻¹‖ +
      ‖(C.g y)⁻¹‖ + ‖C.G y‖ + ‖(C.G y)⁻¹‖ ≤ H)
    (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ E ∈ C.family, E ⊆ V ∧ ∀ y ∈ E, ∀ s ∈ closedUnit C, ∀ u ∈ C.U, u = shift C y s →
      ‖fderiv ℝ C.P u - fderiv ℝ C.P y‖ + |1 - C.a u * (C.a y)⁻¹| + ‖gradient C.a u‖ +
      C.a y * (‖fderiv ℝ (fderiv ℝ C.P) u‖ + ‖fderiv ℝ C.N u‖ +
        ‖fderiv ℝ C.𝓜 u‖ + ‖fderiv ℝ (gradient C.a) u‖) ≤ ε := by
  have hd := (dim C.m C.k).pos
  have h₀ : 0 < ε / 5 := by linarith [hε.1]
  have h₁ (x) (hx : x ∈ V) :
      ‖fderiv ℝ C.P x‖ ≤ H ∧ ‖C.N x‖ ≤ H ∧ ‖C.M (C.P x)‖ ≤ H := by
    have h := hb x hx
    have hn := norm_nonneg (C.N x)
    have hp := norm_nonneg (fderiv ℝ C.P x)
    have hm := norm_nonneg (C.M (C.P x))
    have hi := norm_nonneg ((C.M (C.P x))⁻¹)
    have hg := norm_nonneg ((C.g x)⁻¹)
    have hG := norm_nonneg (C.G x)
    have hGi := norm_nonneg ((C.G x)⁻¹)
    constructor
    · linarith
    constructor <;> linarith
  obtain ⟨E₁,hE₁,hp⟩ := second_observe C hv ho (fun x hx ↦ (h₁ x hx).1) h₀
  obtain ⟨E₂,hE₂,hn⟩ := matrix_observe C hd C.k.pos hv ho C.frame.1 C.frame.2
    (fun x hx ↦ (h₁ x hx).2.1) h₀
  have hmdef : C.S.DefMap C.U (flatten ∘ (C.M ∘ C.P)) :=
    RankAux.compose_def hd (Barrier.NoReturn.position C.toNormal).2 (F := flatten ∘ C.M)
      C.flow.definableM C.position.1
  obtain ⟨E₃,hE₃,hm⟩ := matrix_observe C hd hd hv ho (C.smoothM.of_le (by norm_num)) hmdef
    (fun x hx ↦ (h₁ x hx).2.2) h₀
  obtain ⟨E₄,hE₄,ha⟩ := hessian_observe C h₀
  have ht := C.toWidth.complete_family
  refine ⟨_,ht.inter_mem hv (ht.inter_mem hE₁ (ht.inter_mem hE₂ (ht.inter_mem hE₃ hE₄))),
    inter_subset_left,?_⟩
  rintro y ⟨hy,hp',hn',hm',ha'⟩ s hs u hu rfl
  have h := shift_mem C (hv.1 hy) hs
  have hₐ := ha y ha' _ h
  have hₚ := (hp y hp' _ h).2
  have hₙ := (hn y hn' _ h).2
  have hₘ := (hm y hm' _ h).2
  have hd' := derivative_variation C hv hy h₀ (hp y hp') h
  have he : C.𝓜 =ᶠ[𝓝 (shift C y s)] C.M ∘ C.P := by
    filter_upwards [C.base.1.mem_nhds hu] with x hx
    exact C.frozen hx
  rw [he.fderiv_eq]
  linarith only [hₐ,hₚ,hₙ,hₘ,hd']

#print axioms shift_mem
#print axioms small

end DefinableGradient.NormalChart.Foot
