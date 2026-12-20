module

public import DefinableGradient.WorkOrderBarrier
public import DefinableGradient.ZeroSet

/-! # At most two partial mesh cells in a work increase -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable {N : ℕ+} {M x y : ℝ} {d : ℝ → ℝ}

/-- Theorem 3.32 (nri:tilted:order, eq:work-grid).
The grid nodes, with the first cell indexed by zero. -/
def node (N : ℕ+) (j : ℕ) : ℝ := j / (N.val : ℝ)

/-- Theorem 3.32 (nri:tilted:order, eq:work-grid).
The grid intervals are ordered subintervals of the unit interval. -/
theorem node_bounds (N : ℕ+) {j : ℕ} (hj : j < N.val) :
    node N j ∈ Icc 0 1 ∧ node N (j + 1) ∈ Icc 0 1 ∧ node N j < node N (j + 1) ∧
    node N (j + 1) - node N j = (N.val : ℝ)⁻¹ := by
  obtain ⟨hl,hr,hm,he⟩ := WorkPrimitive.midpoint N hj
  have hh := hm.1.trans hm.2
  exact ⟨⟨hl,hh.le.trans hr⟩,⟨hl.trans hh.le,hr⟩,hh,he⟩

/-- Theorem 3.32 (nri:tilted:order, after eq:work-grid-exclusion).
Only one open mesh cell can contain a given endpoint. -/
theorem single_cell (N : ℕ+) (x : ℝ) (hM : 0 ≤ M) :
    (∑ j ∈ Finset.range N.val,
      if node N j < x ∧ x < node N (j + 1) then M / N.val else 0) ≤ M / N.val := by
  have hm : Monotone (node N) :=
    fun _ _ h ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
  by_cases h : ∃ j < N.val, node N j < x ∧ x < node N (j + 1)
  · obtain ⟨k,hk,hl,hr⟩ := h
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk),ite_eq_left ⟨hl,hr⟩]
    intro j _ hj
    apply ite_eq_right
    rintro ⟨ha,hb⟩
    rcases lt_or_gt_of_ne hj with h|h
    · exact hl.not_ge (hb.le.trans (hm h))
    · exact ha.not_ge (hr.le.trans (hm h))
  push Not at h
  rw [Finset.sum_eq_zero]
  · positivity
  · intro j hj
    exact ite_eq_right fun hh ↦ (h j (Finset.mem_range.mp hj) hh.1).not_gt hh.2

/-- Theorem 3.32 (nri:tilted:order, after eq:work-grid-exclusion).
Bound the contribution from one intersection with [x,y].
A whole cell makes zero contribution by the grid exclusion. -/
theorem cell_increment (hM : 0 ≤ M) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hxy : x ≤ y) (hd : ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1, s ≤ t →
      d t - d s ∈ Icc 0 (M * (t - s))) {j : ℕ} (hj : j < N.val)
    (he : x ≤ node N j → node N (j + 1) ≤ y → d (node N j) = d (node N (j + 1))) :
    let P := fun a ↦ max x (min y a)
    d (P (node N (j + 1))) - d (P (node N j)) ≤
      (if node N j < x ∧ x < node N (j + 1) then M / N.val else 0) +
      (if node N j < y ∧ y < node N (j + 1) then M / N.val else 0) := by
  intro P
  obtain ⟨_,_,hlt,hlen⟩ := node_bounds N hj
  have hm (z : ℝ) : P z ∈ Icc 0 1 :=
    ⟨hx.1.trans (le_max_left _ _),max_le hx.2 ((min_le_left _ _).trans hy.2)⟩
  have ha := max_le_max (le_refl x) (min_le_min (le_refl y) hlt.le)
  have hb : d (P (node N (j + 1))) - d (P (node N j)) ≤ M / N.val := by
    have hs : P (node N (j + 1)) - P (node N j) ≤ node N (j + 1) - node N j := by
      unfold P
      grind
    rw [div_eq_mul_inv,← hlen]
    exact (hd _ (hm _) _ (hm _) ha).2.trans (mul_le_mul_of_nonneg_left hs hM)
  have hn : 0 ≤ M / (N.val : ℝ) := by positivity
  split
  · exact hb.trans (le_add_of_nonneg_right (by split <;> first | assumption | exact le_rfl))
  rw [zero_add]
  split
  · exact hb
  unfold P
  grind

/-- Theorem 3.32 (nri:tilted:order, after eq:work-grid-exclusion).
Telescope over all grid cells. Only the two endpoints can contribute. -/
theorem limit_gain (N : ℕ+) (hM : 0 ≤ M) (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1)
    (hd : ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1, s ≤ t → d t - d s ∈ Icc 0 (M * (t - s)))
    (he : ∀ j < N.val, x ≤ node N j → node N (j + 1) ≤ y →
      d (node N j) = d (node N (j + 1))) :
    d y - d x ≤ 2 * M / N.val := by
  rcases le_total y x with h|h
  · exact (sub_nonpos.mpr (sub_nonneg.mp (hd y hy x hx h).1)).trans (by positivity)
  let P := fun j ↦ d (max x (min y (node N j)))
  have h₀ : P 0 = d x := by simp [P,node,min_eq_right hy.1,max_eq_left hx.1]
  have hn : (0 : ℝ) < N.val := by exact_mod_cast N.pos
  have h₁ : P N.val = d y := by
    simp only [P,node,div_self hn.ne',min_eq_left hy.2,max_eq_right h]
  have hu := Finset.sum_le_sum (s := Finset.range N.val) fun j hj ↦
    cell_increment hM hx hy h hd (Finset.mem_range.mp hj) (he j (Finset.mem_range.mp hj))
  rw [Finset.sum_add_distrib] at hu
  rw [← h₁,← h₀,← Finset.sum_range_sub P]
  exact (hu.trans (add_le_add (single_cell N x hM) (single_cell N y hM))).trans_eq (by ring)

#print axioms limit_gain
#print axioms node
#print axioms node_bounds
#print axioms single_cell
#print axioms cell_increment

end DefinableGradient.Levels.WorkOrder
