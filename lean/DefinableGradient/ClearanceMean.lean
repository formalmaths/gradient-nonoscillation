module

public import DefinableGradient.ClearanceBalls
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Mean value estimates for a cleared width -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Width
open OMinimal Formula Minimum FrameWeighted

variable {m : ℕ} {E : Set (Point m)} {f : Point m → ℝ}

/-- Lemma 3.8 (lem:clearance), mean value theorem along the segment
from y to y + r b inside the closed ball. -/
theorem ball_mean (ho : IsOpen E) (hf : ContDiffOn ℝ 1 f E) {y b : Point m} {r : ℝ}
    (hb : ‖b‖ = 1) (hr : 0 < r) (h : Metric.closedBall y r ⊆ E) :
    y + r • b ∈ Metric.closedBall y r ∧
    ∃ z ∈ Metric.closedBall y r, r * D f b z = f (y + r • b) - f y := by
  let x (t : ℝ) := y + (r*t) • b
  have hx (t) (ht : t ∈ Icc (0 : ℝ) 1) : x t ∈ Metric.closedBall y r := by
    unfold x
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,hb,mul_one,
      Real.norm_of_nonneg (mul_nonneg hr.le ht.1)]
    exact mul_le_of_le_one_right hr.le ht.2
  have hd (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (f ∘ x) (r * D f b (x t)) t :=
    FrameWeighted.line ((hf.contDiffAt
      (ho.mem_nhds (h (hx t ht)))).differentiableAt one_ne_zero)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (f ∘ x) (fun t ↦ r * D f b (x t))
    zero_lt_one (fun t h' ↦ (hd t h').continuousAt.continuousWithinAt)
    (fun t h' ↦ hd t (Ioo_subset_Icc_self h'))
  refine ⟨?_,x t,hx t (Ioo_subset_Icc_self ht),?_⟩
  · simpa only [x,mul_one] using hx 1 (right_mem_Icc.mpr zero_le_one)
  simpa only [Function.comp_apply,x,mul_one,mul_zero,zero_smul,add_zero,sub_zero,div_one] using he

variable (C : Width)

/-- Lemma 3.8(iii) (lem:clearance), a uniformly negative derivative in
one unit direction contradicts positivity on the ball of radius 2a/ε. -/
theorem no_decrease {ε : ℝ} (hε : 0 < ε) {b : Point C.m} (hb : ‖b‖ = 1) :
    {y ∈ C.U | D C.a b y ≤ -ε} ∉ C.family := by
  intro he
  obtain ⟨V,hv,h⟩ := C.persistence_original (2/ε) (by positivity) _ he
  obtain ⟨y,hy⟩ := C.complete_family.member_nonempty hv
  change Point C.m at y
  have ha := C.width.2.1 y (hv.1 hy)
  have hr : 0 < 2/ε * C.a y := by positivity
  have hh := h y hy
  obtain ⟨hx,z,hz,hmean⟩ := ball_mean C.base.1 (C.width.1.of_le (by norm_num))
    hb hr (hh.trans (fun _ h' ↦ h'.1))
  have hle := mul_le_mul_of_nonneg_left (hh hz).2 hr.le
  have hx' : C.a (y + (2/ε * C.a y) • b) ≤ -C.a y := by
    rw [hmean,show 2/ε * C.a y * -ε = -2 * C.a y by field_simp] at hle
    linarith
  exact (C.width.2.1 _ (hh hx).1).not_ge (hx'.trans (neg_nonpos.mpr ha.le))

/-- Lemma 3.8(iii) (lem:clearance), completeness gives a two-sided
bound for each directional derivative by testing both signs. -/
theorem small_direction {ε : ℝ} (hε : 0 < ε) {b : Point C.m} (hb : ‖b‖ = 1) :
    ∃ V ∈ C.family, ∀ y ∈ V, |D C.a b y| ≤ ε := by
  have aux (v : Point C.m) (hv : ‖v‖ = 1) :
      C.U \ {y ∈ C.U | D C.a v y ≤ -ε} ∈ C.family := by
    have hd := D_def C.positiveDim C.base.1 C.width.2.2
      (C.width.1.differentiableOn (by norm_num)) v
    have ht : C.S.DefSet {y ∈ C.U | D C.a v y ≤ -ε} := by
      have hh := exists_real C.positiveDim (P := fun y t ↦
        (y ∈ C.U ∧ t = D C.a v y) ∧ t ≤ -ε)
        ((ScalarCounts.value_test (Nat.succ_pos _) hd (first _ 1) (second _ 1 0)).conj
          ((second _ 1 0).le (Formula.const (-ε)) C.S))
      apply iff_test hh
      intro y
      exact ⟨fun ⟨_,⟨h,he⟩,hl⟩ ↦ ⟨h,he.symm.trans_le hl⟩,
        fun h ↦ ⟨_,⟨h.1,rfl⟩,h.2⟩⟩
    exact (C.complete_family.choice {y ∈ C.U | D C.a v y ≤ -ε} (fun _ h ↦ h.1) ht).resolve_left
      (C.no_decrease hε hv)
  refine ⟨_,C.complete_family.inter_mem (aux b hb) (aux (-b) (by rwa [norm_neg])),?_⟩
  rintro y ⟨⟨hy,h₁⟩,_,h₂⟩
  have hl : -ε < D C.a b y := lt_of_not_ge (fun h ↦ h₁ ⟨hy,h⟩)
  have hu : -ε < D C.a (-b) y := lt_of_not_ge (fun h ↦ h₂ ⟨hy,h⟩)
  rw [D,map_neg,neg_lt_neg_iff] at hu
  exact abs_le.mpr ⟨hl.le,hu.le⟩

/-- Lemma 3.8(iii) (lem:clearance), the square-root dimension estimate
on the coordinates of the gradient. -/
theorem small_derivative : C.Osmall (fderiv ℝ C.a) (fun _ ↦ 1) := by
  intro ε hε
  have hm : 0 < C.m := C.positiveDim
  have h : 0 < Real.sqrt C.m := by positivity
  let e := EuclideanSpace.basisFun (Fin C.m) ℝ
  obtain ⟨V,hv,hb⟩ := C.common (P := fun i y ↦ |D C.a (e i) y| ≤ ε / Real.sqrt C.m)
    (fun i ↦ C.small_direction (div_pos hε h) (e.norm_eq_one i))
  refine ⟨V,hv,?_⟩
  intro y _ hy
  change ‖(fderiv ℝ C.a y : Point C.m →L[ℝ] ℝ)‖ ≤ ε * 1
  erw [mul_one,← toDual_gradient,LinearIsometryEquiv.norm_map]
  refine (column_bound _ (div_pos hε h).le ?_).trans_eq (mul_div_cancel₀ ε h.ne')
  intro i
  erw [← EuclideanSpace.inner_basisFun_real,inner_gradient_left]
  exact hb y hy i

#print axioms ball_mean
#print axioms no_decrease
#print axioms small_direction
#print axioms small_derivative

end DefinableGradient.NormalChart.Width
