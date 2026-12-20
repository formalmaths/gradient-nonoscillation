module

public import DefinableGradient.PolarOrderGap

/-! # The exterior cut between two separated labels -/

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

include hw hp hinv hpmono hμmono in
/-- Theorem 4.8 (nri:polar, eq:polar-cut). Insert a strict barrier
in the band gap and transfer the sign with Lemma 4.5. -/
theorem cut (hE : E ∈ family C) (ho : IsOpen E)
    (hμ : ∀ i, ContinuousOn (μ i) (E ×ˢ Icc 0 1))
    (hd : ∀ i, ContinuousOn (d i) (Icc 0 1))
    (hu : ∀ i, Uniform (m := ⟨C.m + 1, Nat.succ_pos _⟩)
      (family C) E (fun y u ↦ μ i (y, u)) (d i))
    (he : ∀ i, ∀ u ∈ Ioo 0 1, ContDiffOn ℝ 1 (fun y ↦ e i (y, u)) E ∧
      C.S.DefScalar E (fun y ↦ e i (y, u)))
    (hbar : ∀ O ∈ family C, O ⊆ E → ∀ c : ℝ, 0 < c → ∀ g h : Point (C.m + 1) → ℝ,
      ContDiffOn ℝ 1 g E → C.S.DefScalar E g → ContDiffOn ℝ 1 h E → C.S.DefScalar E h →
      (∀ y ∈ O, c ≤ w (y, h y) - w (y, g y)) →
      ∃ A ∈ family C, A ⊆ O ∧ ∃ φ : Point (C.m + 1) → ℝ,
        ContDiffOn ℝ 1 φ E ∧ C.S.DefScalar E φ ∧ (∀ y ∈ A, φ y ∈ Ioo (g y) (h y)) ∧
        ∀ b ∈ times C A, C.energy b = φ (C.Q b) →
          deriv (fun t ↦ C.energy t - φ (C.Q t)) b < 0) :
    ∀ (i : Fin r) (s t : ℝ), s ∈ Ioo 0 1 → t ∈ Ioo 0 1 → s < t → d i s < d i t →
      {b ∈ times C E | labels C π b i.castSucc ≤ t} ∈ C.exterior ∨
      {b ∈ times C E | s ≤ labels C π b i.castSucc} ∈ C.exterior := by
  intro i s t hs ht hst hlt
  obtain ⟨O, hO, hsub, hg⟩ := gap C hw hp hinv hpmono hμmono hE hμ hd hu i hs ht hst hlt
  obtain ⟨A, ha, hA, φ, hc, hf, hsep, hneg⟩ :=
    hbar O hO hsub ((d i t - d i s) / 2) (half_pos (sub_pos.mpr hlt))
      (fun y ↦ e i (y, s)) (fun y ↦ e i (y, t)) (he i s hs).1 (he i s hs).2
      (he i t ht).1 (he i t ht).2 (fun y hy ↦ (hg y hy).2.1.trans (hg y hy).1)
  have hx := (exterior_original C).1.1
  have hD : times C A ⊆ times C E := fun _ h ↦ ⟨h.1, hsub (hA h.2)⟩
  have hJ : times C E ⊆ C.J := hx.domain hE.1.2.2
  let Δ := fun b ↦ C.energy b - φ (C.Q b)
  rcases transfer_original C E hE.1 ho φ hc hf Δ (fun _ _ ↦ rfl)
      (times C A) ha.1.2.2 hD (fun b hb h ↦ hneg b hb (sub_eq_zero.mp h)) with h | h
  · left
    refine hx.upward (hx.inter ha.1.2.2 h) ?_ ((sep_subset _ _).trans hJ)
    rintro b ⟨hb, hb', hlt'⟩
    refine ⟨hb', ?_⟩
    have hle := (sub_neg.mp (show Δ b < 0 from hlt')).trans (hsep _ hb.2).2
    rw [label, ← hinv i (C.Q b) hb'.2 t ht]
    exact hpmono i _ hb'.2 hle.le
  right
  refine hx.upward (hx.inter ha.1.2.2 h) ?_ ((sep_subset _ _).trans hJ)
  rintro b ⟨hb, hb', hgt⟩
  refine ⟨hb', ?_⟩
  have hle := (hsep _ hb.2).1.trans (sub_pos.mp (show 0 < Δ b from hgt))
  rw [label, ← hinv i (C.Q b) hb'.2 s hs]
  exact hpmono i _ hb'.2 hle.le

#print axioms cut

end DefinableGradient.Polar.ExteriorOrder
