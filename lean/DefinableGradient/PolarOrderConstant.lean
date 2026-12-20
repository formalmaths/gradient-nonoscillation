module

public import DefinableGradient.PolarOrderCut

/-! # Constancy of the limiting primitives on the cluster set -/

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

/-- Theorem 4.8 (nri:polar), after eq:polar-cut. Recurrence on both
sides rules out an increase strictly between two cluster coordinates. -/
theorem no_increase (hE : E ∈ family C)
    (hp : ∀ i, MapsTo (π i) (E ×ˢ univ) (Icc 0 1))
    (hcut : ∀ (i : Fin r) (s t : ℝ), s ∈ Ioo 0 1 → t ∈ Ioo 0 1 → s < t → d i s < d i t →
      {b ∈ times C E | labels C π b i.castSucc ≤ t} ∈ C.exterior ∨
      {b ∈ times C E | s ≤ labels C π b i.castSucc} ∈ C.exterior)
    {x y : Point (r + 1)} (hx : x ∈ cluster C E (labels C π))
    (hy : y ∈ cluster C E (labels C π)) (i : Fin r)
    (hxs : x i.castSucc < s) (hst : s < t) (hty : t < y i.castSucc) :
    d i t ≤ d i s := by
  obtain ⟨_, _, _, hs, hrec⟩ := cluster_data C hE hp
  have h₀ := (hs hx i.castSucc).1.trans_lt hxs
  have h₁ := hty.trans_le (hs hy i.castSucc).2
  have hc := PiLp.continuous_apply 2 (fun _ : Fin (r+1) ↦ ℝ) i.castSucc
  have hf := (exterior_original C).1.1
  by_contra! h
  rcases hcut i s t ⟨h₀, hst.trans h₁⟩ ⟨h₀.trans hst, h₁⟩ hst h with ha | ha
  · apply hrec _ (isOpen_Ioi.preimage hc) ⟨y, hy, hty⟩
    exact hf.upward ha (fun _ hb ↦ ⟨hf.domain ha hb, fun h' ↦ hb.2.not_gt h'.2⟩)
      sdiff_subset
  apply hrec _ (isOpen_Iio.preimage hc) ⟨x, hx, hxs⟩
  exact hf.upward ha (fun _ hb ↦ ⟨hf.domain ha hb, fun h' ↦ hb.2.not_gt h'.2⟩)
    sdiff_subset

/-- Theorem 4.8 (nri:polar). Extend constancy on the open interval
between coordinates to its endpoints by continuity of λ. -/
theorem constant (hE : E ∈ family C)
    (hp : ∀ i, MapsTo (π i) (E ×ˢ univ) (Icc 0 1))
    (hcut : ∀ (i : Fin r) (s t : ℝ), s ∈ Ioo 0 1 → t ∈ Ioo 0 1 → s < t → d i s < d i t →
      {b ∈ times C E | labels C π b i.castSucc ≤ t} ∈ C.exterior ∨
      {b ∈ times C E | s ≤ labels C π b i.castSucc} ∈ C.exterior)
    (hd : ∀ i, ContinuousOn (d i) (Icc 0 1))
    (hm : ∀ i, MonotoneOn (d i) (Icc 0 1))
    {x y : Point (r + 1)} (hx : x ∈ cluster C E (labels C π))
    (hy : y ∈ cluster C E (labels C π)) (i : Fin r) :
    d i (x i.castSucc) = d i (y i.castSucc) := by
  wlog hxy : x i.castSucc ≤ y i.castSucc generalizing x y
  · exact (this hy hx (le_of_not_ge hxy)).symm
  rcases hxy.eq_or_lt with h | h
  · rw [h]
  have hs := (cluster_data C hE hp).2.2.2.1
  have hx' := hs hx i.castSucc
  have hy' := hs hy i.castSucc
  let I := Ioo (x i.castSucc) (y i.castSucc)
  have hi : I ⊆ Icc 0 1 := Ioo_subset_Icc_self.trans (Icc_subset_Icc hx'.1 hy'.2)
  have hEq (a) (ha : a ∈ I) (b) (hb : b ∈ I) (hab : a ≤ b) : d i a = d i b := by
    rcases hab.eq_or_lt with rfl | hlt
    · rfl
    exact le_antisymm (hm i (hi ha) (hi hb) hlt.le)
      (no_increase C hE hp hcut hx hy i ha.1 hlt hb.2)
  obtain ⟨c, hc⟩ := nonempty_Ioo.mpr h
  have hc' (a) (ha : a ∈ I) : d i a = d i c := by
    rcases le_total a c with h' | h'
    · exact hEq _ ha _ hc h'
    exact (hEq _ hc _ ha h').symm
  have hcl : closure I = Icc (x i.castSucc) (y i.castSucc) := closure_Ioo h.ne
  exact (((hd i _ hx').mono hi).eq_const_of_mem_closure
    (hcl.symm ▸ left_mem_Icc.mpr h.le) hc').trans
    (((hd i _ hy').mono hi).eq_const_of_mem_closure (hcl.symm ▸ right_mem_Icc.mpr h.le) hc').symm

#print axioms no_increase
#print axioms constant

end DefinableGradient.Polar.ExteriorOrder
