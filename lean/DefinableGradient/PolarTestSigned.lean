module

public import DefinableGradient.PolarTestBalls

/-! # Signed derivative tests on the base -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.PolarTests
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits FrameWeighted

variable (C : Data) {W O : Set (Point C.m)} {a : Point C.m → ℝ}
    {R p τ : ℝ} {t : ℝ} {b : Point C.m}

/-- Lemma 4.4 (lem:polar-type, eq:polar-slope). Test one signed
direction against τ on the open base. -/
theorem derivative_test (_hw : W ∈ C.baseFamily) (ho : IsOpen W)
    (hd : C.S.DefScalar W a) (hc : ContDiffOn ℝ 1 a W) (τ : ℝ) (v : Point C.m) :
    C.S.DefSet {x ∈ W | τ < D a v x} := by
  rcases Nat.eq_zero_or_pos C.m with hm|hm
  · have hz {n : ℕ} (hn : n = 0) (E : Set (Point n)) : C.S.DefSet E := by
      subst n
      exact C.S.all_zero E
    exact hz hm _
  have hg := D_def hm ho hd hc.differentiableOn_one v
  have h := exists_real hm (P := fun y t ↦ (y ∈ W ∧ t = D a v y) ∧ τ < t)
    ((ScalarCounts.value_test (Nat.succ_pos _) hg (first _ 1) (second _ 1 0)).conj
      ((Formula.const τ).lt (second _ 1 0) C.S))
  apply iff_test h
  intro y
  exact ⟨fun ⟨_,⟨hy,he⟩,hlt⟩ ↦ ⟨hy,hlt.trans_eq he⟩,fun h ↦ ⟨_,⟨h.1,rfl⟩,h.2⟩⟩

/-- Lemma 4.4 (lem:polar-type, eq:polar-slope). If the large side
of a derivative test is not selected, all the corresponding closed
balls lie on the small side on an exterior member. -/
theorem small_side (hw : W ∈ C.baseFamily) (ho : IsOpen W)
    (hd : C.S.DefScalar W a) (hc : ContDiffOn ℝ 1 a W)
    (hp : 0 < p) (v : Point C.m)
    (hn : {x ∈ W | τ < D a v x} ∉ C.baseFamily) :
    {t ∈ C.positiveTimes | ∀ x ∈ ball C t p, D a v x ≤ τ} ∈ C.exterior := by
  let E := {x ∈ W | τ < D a v x}
  have he : C.S.DefSet E := derivative_test C hw ho hd hc τ v
  have hlate := (C.complete _ he).1.resolve_left (fun h ↦ hn ⟨sep_subset _ _ |>.trans hw.1,he,h⟩)
  have h : W \ E ∈ C.baseFamily := by
    refine ⟨sdiff_subset.trans hw.1,C.S.difference hw.2.1 he,?_⟩
    exact C.time.upward (C.time.inter hw.2.2 hlate)
      (fun _ ht ↦ ⟨ht.1.1,ht.1.2,fun h' ↦ ht.2.2 ⟨ht.1.1,h'⟩⟩)
      (fun _ ht ↦ C.time.domain C.visits.1 ht.1)
  have ht := (exterior_original C).1
  refine ht.1.upward (base_ball C h hp) ?_ (fun _ h ↦ ht.1.domain ht.2.2.1 h.1)
  exact fun _ h ↦ ⟨h.1,fun _ hx ↦ le_of_not_gt (fun h' ↦ (h.2 hx).2 ⟨(h.2 hx).1,h'⟩)⟩

/-- Lemma 4.4 (lem:polar-type, eq:polar-slope). Convert the m
coordinate bounds into the stated operator bound, also for m = 0. -/
theorem operator_bound (hτ : 0 < τ) (hs : ∀ i : Fin C.m,
    |D a (EuclideanSpace.basisFun (Fin C.m) ℝ i) b| ≤ τ) :
    ‖fderiv ℝ a b‖ ≤ (C.m + 1 : ℝ) * τ := by
  rw [← toDual_gradient,LinearIsometryEquiv.norm_map]
  have h : Real.sqrt C.m ≤ (C.m + 1 : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [sq_nonneg (C.m : ℝ)]⟩
  refine (column_bound _ hτ.le ?_).trans (mul_le_mul_of_nonneg_right h hτ.le)
  intro i
  erw [← EuclideanSpace.inner_basisFun_real,inner_gradient_left]
  exact hs i

#print axioms derivative_test
#print axioms small_side
#print axioms operator_bound

end DefinableGradient.Excursions.PolarTests
