module

public import DefinableGradient.WorkOrderLabelDef

/-! # Continuity, monotonicity and gaps of the completed work -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable {m r : ℕ} {V : Set (Point m)} {M : ℝ}
    {α β : Fin r → Point m → ℝ} {e f v : Fin r → Point m × ℝ → ℝ}

/-- Theorem 3.32 (nri:tilted:order, eq:work-stack). The completed
work uses the full primitive at the clipped inverse of each band. -/
def work (f v : Fin r → Point m × ℝ → ℝ) (z : Point m × ℝ) :=
  ∑ i, primitive (f i) z.1 (v i z)

/-- Theorem 3.32 (nri:tilted:order, it:work-stack and it:work-gaps).
Continuity, range and monotonicity on the full cylinder. -/
theorem work_data (hM : 1 ≤ M)
    (hv : ∀ i, ContinuousOn (v i) (V ×ˢ univ) ∧ MapsTo (v i) (V ×ˢ univ) (Icc 0 1) ∧
      ∀ y ∈ V, Monotone (fun E ↦ v i (y, E)))
    (hp : ∀ i, ContinuousOn (Function.uncurry (primitive (f i))) (V ×ˢ Icc 0 1))
    (hi : ∀ i, ∀ y ∈ V, ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1, s ≤ t →
      primitive (f i) y t - primitive (f i) y s ∈ Icc 0 (M * (t - s))) :
    ContinuousOn (work f v) (V ×ˢ univ) ∧ MapsTo (work f v) (V ×ˢ univ) (Icc 0 (r * M)) ∧
    Bornology.IsBounded (work f v '' (V ×ˢ univ)) ∧
    ∀ y ∈ V, Monotone (fun E ↦ work f v (y, E)) := by
  have hr : MapsTo (work f v) (V ×ˢ univ) (Icc 0 (r * M)) := by
    rintro ⟨y,E⟩ hz
    have h (i) : primitive (f i) y (v i (y,E)) ∈ Icc 0 M := by
      have ht := (hv i).2.1 hz
      have h := hi i y hz.1 0 (left_mem_Icc.mpr zero_le_one) _ ht ht.1
      rw [show primitive (f i) y 0 = 0 from intervalIntegral.integral_same,sub_zero,sub_zero] at h
      exact ⟨h.1,h.2.trans (mul_le_of_le_one_right (zero_le_one.trans hM) ht.2)⟩
    exact ⟨Finset.sum_nonneg fun i _ ↦ (h i).1,
      (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (h i).2).trans_eq (by simp)⟩
  refine ⟨?_,hr,isCompact_Icc.isBounded.subset hr.image_subset,?_⟩
  · unfold work
    apply continuousOn_finsetSum
    intro i _
    exact (hp i).comp (continuousOn_fst.prodMk (hv i).1) (fun _ h ↦ ⟨h.1,(hv i).2.1 h⟩)
  · intro y hy a b hab
    exact Finset.sum_le_sum fun i _ ↦ sub_nonneg.mp (hi i y hy _
      ((hv i).2.1 (show (y,a) ∈ V ×ˢ univ from ⟨hy,trivial⟩)) _
      ((hv i).2.1 (show (y,b) ∈ V ×ˢ univ from ⟨hy,trivial⟩)) ((hv i).2.2 y hy hab)).1

/-- Theorem 3.32 (nri:tilted:order, it:work-gaps). If two labels
differ, an intermediate label yields a level strictly in the gap. -/
theorem work_gap {A : Set (Point m × ℝ)} {y : Point m} {a b : ℝ} (hab : a < b)
    (hg : ({y} ×ˢ Ioo a b) ∩ A = ∅)
    (hb : ∀ i, StrictMonoOn (fun t ↦ e i (y, t)) (Ioo 0 1) ∧
      BijOn (fun t ↦ e i (y, t)) (Ioo 0 1) (Ioo (α i y) (β i y)))
    (hl : ∀ i, ∀ t ∈ Ioo 0 1, (y, e i (y, t)) ∈ A) (f : Fin r → Point m × ℝ → ℝ) :
    work f (fun i ↦ label (α i) (β i) (e i)) (y, a) =
    work f (fun i ↦ label (α i) (β i) (e i)) (y, b) := by
  unfold work
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (primitive (f i) y)
  obtain ⟨hm,hi⟩ := hb i
  apply (label_monotone hm hi hab.le).eq_of_not_lt
  intro h
  obtain ⟨t,ht,hu⟩ := exists_between h
  have hv : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨(label_active hi a).1.1.trans_lt ht,hu.trans_le (label_active hi b).1.2⟩
  have hh : (y, e i (y,t)) ∈ ({y} ×ˢ Ioo a b) ∩ A :=
    ⟨⟨rfl,(cuts hm hi a hv).1.mp ht,(cuts hm hi b hv).2.mp hu⟩,hl i t hv⟩
  rw [hg] at hh
  exact hh

#print axioms work
#print axioms work_data
#print axioms work_gap

end DefinableGradient.Levels.WorkOrder
