module

public import DefinableGradient.WorkOrderLast

/-! # The inverse label and its order cuts -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable {m : ℕ} {V : Set (Point m)} {α β : Point m → ℝ}
    {e : Point m × ℝ → ℝ} {y : Point m} {v E : ℝ}

/-- Theorem 3.32 (nri:tilted:order, eq:work-inverse). Extend the
inverse of the increasing open-band coordinate by 0 and 1. -/
def label (α β : Point m → ℝ) (e : Point m × ℝ → ℝ) (z : Point m × ℝ) : ℝ :=
  if z.2 ≤ α z.1 then 0 else if z.2 < β z.1 then
    Function.invFunOn (fun t ↦ e (z.1,t)) (Ioo 0 1) z.2 else 1

/-- Theorem 3.32 (nri:tilted:order, it:work-inverse).
The inverse is exact on each open band. -/
theorem label_inverse
    (hb : BijOn (fun t ↦ e (y, t)) (Ioo 0 1) (Ioo (α y) (β y)))
    (hv : v ∈ Ioo (0 : ℝ) 1) : label α β e (y, e (y, v)) = v := by
  have h := hb.mapsTo hv
  simp only [label,ite_eq_right (not_le.mpr h.1),ite_eq_left h.2]
  exact hb.injOn.leftInvOn_invFunOn hv

/-- Theorem 3.32 (nri:tilted:order, eq:work-inverse).
Recovering the energy and detecting active bands. -/
theorem label_active
    (hb : BijOn (fun t ↦ e (y, t)) (Ioo 0 1) (Ioo (α y) (β y)))
    (E : ℝ) :
    label α β e (y, E) ∈ Icc 0 1 ∧
    (label α β e (y, E) ∈ Ioo 0 1 ↔ E ∈ Ioo (α y) (β y)) ∧
    (E ∈ Ioo (α y) (β y) → e (y, label α β e (y, E)) = E) := by
  by_cases hi : E ∈ Ioo (α y) (β y)
  · obtain ⟨t,ht,rfl⟩ := hb.surjOn hi
    rw [label_inverse hb ht]
    exact ⟨Ioo_subset_Icc_self ht,iff_of_true ht hi,fun _ ↦ rfl⟩
  have hh : label α β e (y,E) = 0 ∨ label α β e (y,E) = 1 := by
    simp only [label]
    split
    · exact Or.inl rfl
    · rename_i h
      rw [ite_eq_right (fun h' ↦ hi ⟨lt_of_not_ge h,h'⟩)]
      exact Or.inr rfl
  rcases hh with h|h <;> simp [h,hi]

/-- Theorem 3.32 (nri:tilted:order, eq:work-cuts). Both strict
cuts, including levels at or beyond either endpoint. -/
theorem cuts (hm : StrictMonoOn (fun t ↦ e (y, t)) (Ioo 0 1))
    (hb : BijOn (fun t ↦ e (y, t)) (Ioo 0 1) (Ioo (α y) (β y)))
    (E : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) :
    (label α β e (y, E) < v ↔ E < e (y, v)) ∧
    (v < label α β e (y, E) ↔ e (y, v) < E) := by
  have h := hb.mapsTo hv
  by_cases hlo : E ≤ α y
  · have hh := hlo.trans_lt h.1
    rw [show label α β e (y,E) = 0 from ite_eq_left hlo]
    exact ⟨iff_of_true hv.1 hh,iff_of_false hv.1.not_gt hh.not_gt⟩
  by_cases hhi : E < β y
  · obtain ⟨t,ht,rfl⟩ := hb.surjOn ⟨lt_of_not_ge hlo,hhi⟩
    rw [label_inverse hb ht]
    exact ⟨(hm.lt_iff_lt ht hv).symm,(hm.lt_iff_lt hv ht).symm⟩
  have hh := h.2.trans_le (le_of_not_gt hhi)
  simp only [label,ite_eq_right hlo,ite_eq_right hhi]
  exact ⟨iff_of_false hv.2.not_gt hh.not_gt,iff_of_true hv.2 hh⟩

/-- Theorem 3.32 (nri:tilted:order, it:work-monotone).
An interior cut would separate any alleged reversed pair. -/
theorem label_monotone (hm : StrictMonoOn (fun t ↦ e (y, t)) (Ioo 0 1))
    (hb : BijOn (fun t ↦ e (y, t)) (Ioo 0 1) (Ioo (α y) (β y))) :
    Monotone (fun E ↦ label α β e (y, E)) := by
  intro a b hab
  by_contra! h
  obtain ⟨t,hl,hr⟩ := exists_between h
  have ht : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨(label_active hb b).1.1.trans_lt hl,hr.trans_le (label_active hb a).1.2⟩
  exact hab.not_gt (((cuts hm hb b ht).1.mp hl).trans ((cuts hm hb a ht).2.mp hr))

#print axioms label
#print axioms label_inverse
#print axioms label_active
#print axioms cuts
#print axioms label_monotone

end DefinableGradient.Levels.WorkOrder
