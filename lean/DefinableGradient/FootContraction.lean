module

public import DefinableGradient.FootUniform
public import DefinableGradient.Coercive

/-! # The two contraction inequalities on one open member -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ι : Point C.m × Point C.k × Point C.m → Jet C.m C.k)

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:contraction), smallness at
the center for arbitrary positive tolerances, also used for ψ. -/
theorem center_small
    (hi : ∀ y ∈ C.U, ∀ z, ∀ u ∈ C.U, ι (y, z, u) = (y, C.a y, gradient C.a y, z, u))
    {V : Set (Point C.m)} (hv : V ∈ C.family) (hs : V ⊆ base C)
    {H : ℝ} (hH : 1 ≤ H) (hg : ∀ y ∈ V, ‖(C.g y)⁻¹‖ ≤ H) {ε : ℝ} (hε : 0 < ε) :
    ∃ E ∈ C.family, E ⊆ V ∧ ∀ y ∈ E, ∀ z ∈ enlarged C,
      ‖chartAction (C.g y)⁻¹ (residual C ι ((y, z), 0))‖ ≤ ε := by
  let L := (C.K + 2) ^ 2 + 1
  have hl : 0 < L := by unfold L; positivity
  have hh := zero_lt_one.trans_le hH
  obtain ⟨D,hD,hd⟩ := C.toWidth.small_derivative (ε / (H * L)) (by positivity)
  refine ⟨_,C.toWidth.complete_family.inter_mem hv hD,inter_subset_left,?_⟩
  rintro y ⟨hy,hy'⟩ z hz
  have h₁ : ‖z‖ < C.K + 2 := by simpa only [enlarged,Metric.mem_ball,dist_zero_right] using hz
  have h₂ : |(2 : ℝ)⁻¹ * (‖z‖ ^ 2 - 1)| ≤ L := by
    have h₃ := pow_le_pow_left₀ (norm_nonneg _) h₁.le 2
    unfold L
    rw [abs_le]
    constructor <;> linarith [sq_nonneg ‖z‖,sq_nonneg (C.K + 2)]
  have h₄ : ‖gradient C.a y‖ ≤ ε / (H * L) := by
    rw [gradient,LinearIsometryEquiv.norm_map]
    exact (hd _ (hv.1 hy) hy').trans_eq (mul_one _)
  refine (Freezing.action (hg y hy) _).trans ?_
  rw [center C ι hi (hs hy) hz,norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ H * (L * (ε / (H * L))) := by gcongr
    _ = ε := by rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)]

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:contraction), the two estimates
on a common open family member. -/
theorem contraction
    (hi : ∀ y ∈ C.U, ∀ z, ∀ u ∈ C.U, ι (y, z, u) = (y, C.a y, gradient C.a y, z, u))
    {V : Set (Point C.m)} (hv : V ∈ C.family) (ho : IsOpen V)
    {H : ℝ} (hb : ∀ y ∈ V,
      ‖fderiv ℝ C.P y‖ + ‖C.N y‖ + ‖C.M (C.P y)‖ + ‖(C.M (C.P y))⁻¹‖ +
      ‖(C.g y)⁻¹‖ + ‖C.G y‖ + ‖(C.G y)⁻¹‖ ≤ H)
    (hH : 1 ≤ H) (hs : V ⊆ base C) :
    ∃ W ∈ C.family, IsOpen W ∧ W ⊆ V ∧ ∀ y ∈ W, ∀ z ∈ enlarged C,
      ‖chartAction (C.g y)⁻¹ (residual C ι ((y, z), 0))‖ ≤ 1 / 4 ∧
      ∀ s ∈ closedUnit C,
        ‖1 - (C.g y)⁻¹ * jacobian (fun t ↦ residual C ι ((y, z), t)) s‖ ≤ 1 / 2 := by
  have hh := zero_lt_one.trans_le hH
  have hg (y) (hy : y ∈ V) := (parts C (hb y hy)).2.2.1
  obtain ⟨D,hD,hd,hc⟩ := center_small C ι hi hv hs hH hg (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨E,hE,_,he⟩ := jac_uniform C ι hi hv ho hb hH hs ((1/2)/H) (by positivity)
  have ht := C.toWidth.complete_family
  refine ⟨_,ht.interior_mem (ht.inter_mem hD hE),isOpen_interior,
    interior_subset.trans (inter_subset_left.trans hd),?_⟩
  intro y hy z hz
  obtain ⟨hy₁,hy₂⟩ := interior_subset hy
  refine ⟨hc y hy₁ z hz,?_⟩
  intro s hunit
  have hu := (Bands.graph_metric_pos C.toNormal (hv.1 (hd hy₁))).isUnit
  have hinv := Matrix.nonsing_inv_mul (C.g y) ((isUnit_iff_isUnit_det _).mp hu)
  rw [← hinv,← Matrix.mul_sub]
  refine (l2_opNorm_mul _ _).trans ?_
  rw [norm_sub_rev]
  refine (mul_le_mul (hg y (hd hy₁)) (he y hy₂ z hz s hunit) (norm_nonneg _) hh.le).trans_eq ?_
  rw [mul_div_cancel₀ _ hh.ne']

#print axioms center_small
#print axioms contraction

end DefinableGradient.NormalChart.Foot
