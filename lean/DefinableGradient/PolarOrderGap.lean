module

public import DefinableGradient.PolarOrderCluster

/-! # A positive gap in a single band of the completed work -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.ExteriorOrder
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {O : Set (Point (C.m + 1))} {s t : ℝ}

open Levels
variable {E : Set (Point (C.m + 1))} {θ : Point (C.m + 1) × ℝ → ℝ} {u : ℝ}

variable {r : ℕ} {π μ : Fin r → Point (C.m + 1) × ℝ → ℝ}
    {w : Point (C.m + 1) × ℝ → ℝ} {d : Fin r → ℝ → ℝ}

variable {e : Fin r → Point (C.m + 1) × ℝ → ℝ}
  (hw : ∀ y ∈ E, ∀ a, w (y, a) = ∑ i, μ i (y, π i (y, a)))
  (hp : ∀ i, MapsTo (π i) (E ×ˢ univ) (Icc 0 1))
  (hinv : ∀ i, ∀ y ∈ E, ∀ u ∈ Ioo 0 1, π i (y, e i (y, u)) = u)
  (hpmono : ∀ i, ∀ y ∈ E, Monotone (fun v ↦ π i (y, v)))
  (hμmono : ∀ i, ∀ y ∈ E, MonotoneOn (fun u ↦ μ i (y, u)) (Icc 0 1))

/-- Theorem 4.8 (nri:polar, eq:polar-uniform). Evaluate the
supremum estimate at every point of the closed interval. -/
theorem uniform (hE : E ∈ family C)
    (hμ : ∀ i, ContinuousOn (μ i) (E ×ˢ Icc 0 1))
    (hd : ∀ i, ContinuousOn (d i) (Icc 0 1))
    (hu : ∀ i, Uniform (m := ⟨C.m + 1, Nat.succ_pos _⟩)
      (family C) E (fun y u ↦ μ i (y, u)) (d i))
    (i : Fin r) {ε : ℝ} (hε : 0 < ε) :
    ∃ O ∈ family C, O ⊆ E ∧ ∀ y ∈ O, ∀ v ∈ Icc 0 1, |μ i (y, v) - d i v| ≤ ε := by
  obtain ⟨V, hv, h⟩ := hu i ε hε
  refine ⟨_, (complete C).inter_mem hv hE, inter_subset_right, ?_⟩
  intro y hy v ht
  have hc : ContinuousOn (fun t ↦ μ i (y, t)) (Icc 0 1) :=
    (hμ i).comp (continuousOn_const.prodMk continuousOn_id) (fun _ hz ↦ ⟨hy.2, hz⟩)
  have hb := (isCompact_Icc.image_of_continuousOn (hc.sub (hd i)).abs).bddAbove
  have h' := h y hy.2 hy.1
  rw [mul_one] at h'
  exact (le_csSup hb (mem_image_of_mem _ ht)).trans ((le_abs_self _).trans h')

include hw hp hpmono hμmono in
/-- Theorem 4.8 (nri:polar, eq:polar-projection-order and eq:polar-level-order).
The difference of completed works is a sum of nonnegative increments. -/
theorem increments (y) (hy : y ∈ E) (a b : ℝ) (hab : a ≤ b) :
    w (y, a) ≤ w (y, b) ∧ ∀ i,
      μ i (y, π i (y, b)) - μ i (y, π i (y, a)) ≤ w (y, b) - w (y, a) := by
  have h (i) : μ i (y, π i (y, a)) ≤ μ i (y, π i (y, b)) :=
    hμmono i y hy (hp i ⟨hy, mem_univ _⟩) (hp i ⟨hy, mem_univ _⟩) (hpmono i y hy hab)
  rw [hw _ hy, hw _ hy, ← Finset.sum_sub_distrib]
  exact ⟨Finset.sum_le_sum (fun i _ ↦ h i), fun i ↦
    Finset.single_le_sum (fun j _ ↦ sub_nonneg.mpr (h j)) (Finset.mem_univ i)⟩

include hw hp hinv hpmono hμmono in
/-- Theorem 4.8 (nri:polar, eq:polar-band-gap). An interior increase of
λ gives at least half that increase in the completed work. -/
theorem gap (hE : E ∈ family C)
    (hμ : ∀ i, ContinuousOn (μ i) (E ×ˢ Icc 0 1))
    (hd : ∀ i, ContinuousOn (d i) (Icc 0 1))
    (hu : ∀ i, Uniform (m := ⟨C.m + 1, Nat.succ_pos _⟩)
      (family C) E (fun y u ↦ μ i (y, u)) (d i))
    (i : Fin r) (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1) (hst : s < t) (hlt : d i s < d i t) :
    ∃ O ∈ family C, O ⊆ E ∧ ∀ y ∈ O,
      μ i (y, t) - μ i (y, s) ≤ w (y, e i (y, t)) - w (y, e i (y, s)) ∧
      (d i t - d i s) / 2 ≤ μ i (y, t) - μ i (y, s) ∧ 0 < (d i t - d i s) / 2 := by
  obtain ⟨O, ho, hsub, h⟩ := uniform C hE hμ hd hu i (show 0 < (d i t - d i s) / 4 by linarith)
  refine ⟨O, ho, hsub, ?_⟩
  intro y hy
  have he := hsub hy
  have hlt' : e i (y, s) < e i (y, t) := by
    by_contra! hn
    have h' : π i (y, e i (y, t)) ≤ π i (y, e i (y, s)) := hpmono i y he hn
    rw [hinv i y he _ ht, hinv i y he _ hs] at h'
    exact hst.not_ge h'
  have hi := (increments C hw hp hpmono hμmono y he _ _ hlt'.le).2 i
  rw [hinv i y he _ ht, hinv i y he _ hs] at hi
  refine ⟨hi, ?_, by linarith⟩
  linarith [(abs_le.mp (h y hy _ (Ioo_subset_Icc_self ht))).1,
    (abs_le.mp (h y hy _ (Ioo_subset_Icc_self hs))).2]

#print axioms uniform
#print axioms increments
#print axioms gap

end DefinableGradient.Polar.ExteriorOrder
