module

public import DefinableGradient.WorkPrimitiveCell

/-! # Uniform error estimate for the midpoint mesh -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkPrimitive
open Matrix OMinimal Formula Minimum NormalChart

open intervalIntegral

/-- Lemma 3.29 (lem:work-primitive, eq:kernel-mesh), ξ with i = k + 1. -/
def mid (n : ℕ+) (k : ℕ) : ℝ := (2 * (k : ℝ) + 1) / (2 * n.val)

/-- Lemma 3.29 (lem:work-primitive, eq:kernel-mesh), Rₙ with cells
numbered from zero. -/
def mesh {m : ℕ} (f : Point m × ℝ → ℝ) (n : ℕ+) (y : Point m) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n.val, f (y,mid n k) * max 0 (min s ((k + 1 : ℕ) / (n.val : ℝ)) -
    k / (n.val : ℝ))

/-- Lemma 3.29 (lem:work-primitive, eq:kernel-mesh), location and
length of each cell. -/
theorem midpoint (n : ℕ+) {k : ℕ} (hk : k < n.val) :
    0 ≤ k / (n.val : ℝ) ∧ (k + 1 : ℕ) / (n.val : ℝ) ≤ 1 ∧
    mid n k ∈ Ioo (k / (n.val : ℝ)) ((k + 1 : ℕ) / (n.val : ℝ)) ∧
    (k + 1 : ℕ) / (n.val : ℝ) - k / (n.val : ℝ) = (n.val : ℝ)⁻¹ := by
  have hn : (0 : ℝ) < n.val := by exact_mod_cast n.pos
  refine ⟨by positivity, (div_le_one hn).mpr (by exact_mod_cast hk),?_,?_⟩
  · rw [mid,mem_Ioo]
    push_cast
    constructor <;> field_simp <;> linarith
  · push_cast
    ring

variable {S : OMinimal} {m : ℕ} {V : Set (Point m)} {M : ℝ}
  {f D : Point m × ℝ → ℝ}

/-- Lemma 3.29 (lem:work-primitive, eq:kernel-approx), summing the
cell errors gives the same estimate for every s, endpoints included. -/
theorem approx (hf : Density S V M f)
    (hD : ∀ y ∈ V, ∀ t ∈ Icc 0 1, D (y, t) = primitive f y t)
    {y} (hy : y ∈ V) {K : ℝ}
    (hi : IntervalIntegrable (fun v ↦ |deriv (fun t ↦ f (y, t)) v|) volume 0 1)
    (hb : (∫ v in (0 : ℝ)..1, |deriv (fun t ↦ f (y, t)) v|) ≤ K)
    (n : ℕ+) {s} (hs : s ∈ Icc (0 : ℝ) 1) : |D (y,s) - mesh f n y s| ≤ K / n.val := by
  let a := fun k : ℕ ↦ k / (n.val : ℝ)
  let b := fun k ↦ min s (a k)
  let g := fun t ↦ f (y, t)
  let G := fun t ↦ |deriv g t|
  have hc : ContDiffOn ℝ 1 g (Ioo 0 1) :=
    hf.1.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ h ↦ ⟨hy,h⟩)
  have hn : (0 : ℝ) < n.val := by exact_mod_cast n.pos
  have h0 : a 0 = 0 := by simp [a]
  have h1 : a n.val = 1 := div_self hn.ne'
  have hA (k) (hk : k < n.val) : IntervalIntegrable G volume (a k) (a (k + 1)) := by
    obtain ⟨hl,hr,hm,_⟩ := midpoint n hk
    apply hi.mono_set
    rw [uIcc_of_le (hm.1.trans hm.2).le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hl hr
  have hB (k) (hk : k < n.val) : IntervalIntegrable g volume (b k) (b (k + 1)) := by
    obtain ⟨hl,_,hm,_⟩ := midpoint n hk
    have hle : b k ≤ b (k + 1) := min_le_min le_rfl (hm.1.trans hm.2).le
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mpr
      ((integrable hf hy).mono_set (Ioo_subset_Ioo (le_min hs.1 hl)
        ((min_le_left _ _).trans hs.2)))
  have hE := sum_integral_adjacent_intervals hB
  rw [show b 0 = 0 by simp only [b,h0,min_eq_right hs.1],
    show b n.val = s by simp only [b,h1,min_eq_left hs.2]] at hE
  have hA' := sum_integral_adjacent_intervals hA
  rw [h0,h1] at hA'
  rw [hD y hy s hs,show primitive f y s = _ from hE.symm,mesh,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range n.val, (n.val : ℝ)⁻¹ * ∫ t in a k..a (k + 1), G t := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      obtain ⟨hl,hr,hm,hw⟩ := midpoint n (Finset.mem_range.mp hk)
      rw [← hw]
      exact cell hc (integrable hf hy) (hA _ (Finset.mem_range.mp hk)) hl hr hm s
    _ ≤ _ := by
      rw [← Finset.mul_sum,hA',div_eq_mul_inv,mul_comm K]
      exact mul_le_mul_of_nonneg_left hb (by positivity)

#print axioms mid
#print axioms mesh
#print axioms midpoint
#print axioms approx

end DefinableGradient.Levels.WorkPrimitive
