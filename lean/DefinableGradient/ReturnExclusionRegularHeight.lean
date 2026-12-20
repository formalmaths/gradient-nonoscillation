module

public import DefinableGradient.ReturnExclusionRegularJoint

/-! # The common height estimate on the original polar rows -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

namespace Regular

open Return
variable (C : Width) {r : ℕ} {b τ l ρ : ℝ}
    {φ : Fin r → Fin (C.m + 1) → Point (C.m + 1) → ℝ → ℝ}
    {O : Set (Point (C.m + 1))} {W : Set (Point C.m)}
    {g : Point (C.m + 1) → Mat (C.m + 1)}
local notation "𝕍" => (Icc (3 / 5 : ℝ) (9 / 10))

/-- Proposition 6.8 (prop:return, after eq:return-regular-set).
Apply Lemma 6.6 with q = r(m+1), then use r ≤ n and the second smallness
bound imposed on the radius. -/
theorem height {n N : ℕ+} (hr : 0 < r) (hrn : r ≤ n.val)
    (hb : b ∈ Ioc (0 : ℝ) 1) (hτ : 0 < τ) (hl : 0 < l) (hρ : 0 < ρ)
    (hsmall : 2 * (C.m + 1 : ℝ) * n.val * (l + 4 * N.val / τ) * ρ / b < 1 / 25)
    {H : ℝ} (hH : 1 ≤ H) (hW : W ∈ C.family) (hw : IsOpen W)
    (hG : ∀ ξ ∈ W, ‖(C.g ξ)⁻¹‖ ≤ H)
    (hP : @Cap.pair C.m ⁻¹' O ⊆ C.U ×ˢ Ioi (0 : ℝ))
    (hop : IsOpen (@Cap.pair C.m ⁻¹' O)) (hd : DefProduct C.S (@Cap.pair C.m ⁻¹' O))
    (ho : IsOpen O)
    (hy : ∀ ξ ∈ W, ∀ v ∈ 𝕍, Lift.pair ξ (v * C.a ξ) ∈ O)
    (hg : ∀ y ∈ O, (g y)⁻¹ = diskDiag (C.g (Lift.base y))⁻¹ (1 : Mat 1))
    (hφ : ∀ j i,
      let f := fun z : Point (C.m + 1) × ℝ ↦ φ j i z.1 z.2
      ContDiffOn ℝ 1 f (O ×ˢ Ioo 0 ρ) ∧ Cap.DefGraph C.S (O ×ˢ Ioo 0 ρ) (singletonCoord ∘ f))
    (hcount : ∀ j i, ∀ ξ ∈ W, ∀ s ∈ Ioo 0 ρ, ∀ c ∈ Ioo b (2 * b),
      let f := fun v ↦ φ j i (Lift.pair ξ (v * C.a ξ)) s
      {v ∈ 𝕍 | |f v| = c ∧ deriv f v ≠ 0}.encard ≤ N.val) :
    (∀ V ⊆ W, C.S.DefSet V →
      DefProduct C.S {z | z.1 ∈ V ∧ z.2 ∈ bad C.a g φ b τ l ρ z.1}) ∧
    ∃ W' ∈ C.family, IsOpen W' ∧ W' ⊆ W ∧ ∀ ξ ∈ W',
      volume (bad C.a g φ b τ l ρ ξ) ≤
        ENNReal.ofReal (2 * (C.m + 1 : ℝ) * n.val * (l + 4 * N.val / τ) * ρ / b) ∧
      ENNReal.ofReal (2 * (C.m + 1 : ℝ) * n.val * (l + 4 * N.val / τ) * ρ / b) <
        ENNReal.ofReal (1 / 25) := by
  let P := @Cap.pair C.m ⁻¹' O
  let q : ℕ+ := ⟨r * (C.m + 1), Nat.mul_pos hr (Nat.succ_pos _)⟩
  obtain ⟨hc, hd'⟩ := array hr hφ
  have hmap : MapsTo (Height.physical C) (W ×ˢ 𝕍) P := fun x hx ↦ hy x.1 hx.1 x.2 hx.2
  constructor
  · intro V hs hdV
    have he : {z : Point C.m × ℝ | z.1 ∈ V ∧ z.2 ∈ bad C.a g φ b τ l ρ z.1} =
        {z | z.1 ∈ V ∧ z.2 ∈ Height.badRadii C W b τ l ρ (packet φ) z.1} := by
      ext z
      apply and_congr_right
      intro hz
      rw [bad_eq C ho hy hg hφ (hs hz)]
    rw [he]
    have hh (i : Fin q) := Height.height_graphs C (b := b) (τ := τ) (l := l)
      (i := i) q.pos hW hop hmap hc hd'
    exact joint C (fun i ↦ (hh i).1) (fun i ↦ (hh i).2.2.1) hdV hs b
  have hm (k : Fin q) := hcount (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  obtain ⟨W', hW', hw', hs, hm'⟩ :=
    height_original C q N b τ l ρ H hb hτ hl hρ hH W hW hw hG P hP hop hd
      hmap (packet φ) hc hd' hm
  refine ⟨W', hW', hw', hs, fun ξ hξ ↦ ⟨?_,
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hsmall⟩⟩
  have hsub := bad_subset (b := b) (τ := τ) (l := l) C ho hy hg hφ (hs hξ)
  refine (measure_mono hsub).trans ((hm' ξ hξ).trans (ENNReal.ofReal_le_ofReal ?_))
  have hq : 2 * (q.val : ℝ) ≤ 2 * (C.m + 1 : ℝ) * n.val := by
    change 2 * ((r * (C.m + 1) : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm (r : ℝ), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrn) (by positivity)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq (by positivity)) hρ.le) hb.1.le

#print axioms height

end DefinableGradient.Polar.Exclusion.Regular
