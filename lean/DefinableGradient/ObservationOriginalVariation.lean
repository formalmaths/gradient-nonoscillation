module

public import DefinableGradient.ObservationOriginalIndices
import Mathlib.Tactic.Linarith

/-! # Telescoping inside each observation piece and bounding the full sample -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations.Pieces
open Blocks

variable {m q : ℕ} {t : ℕ → ℝ} {H L : Set ℝ} {P : Set (Set ℝ)} {g : ℝ → Point q} {B : ℝ}

/-- Lemma 8.4 (lem:obs-pieces, eq:obs-inside).
For a fixed coordinate, the absolute increments equal increments of
the signed coordinate. Telescope over M_L between its two extremes. -/
theorem coordinate_sum (hB : 0 ≤ B) (hb : ∀ s ∈ L, ‖g s‖ ≤ B)
    (hc : Convex ℝ L) (hg : SignedMonotone g L)
    (hle : ∀ i < m, t i ≤ t (i + 1)) (r : Fin q) :
    ∑ i ∈ inside m t L, |g (t (i + 1)) r - g (t i) r| ≤ 2 * B := by
  classical
  rcases (inside m t L).eq_empty_or_nonempty with hem | hne
  · rw [hem, Finset.sum_empty]
    exact mul_nonneg zero_le_two hB
  obtain ⟨σ, hσ, hmono⟩ := hg
  let φ := fun i ↦ σ r * g (t i) r
  have he (i : ℕ) (hi : i ∈ inside m t L) :
      |g (t (i + 1)) r - g (t i) r| = φ (i + 1) - φ i := by
    obtain ⟨hm, h₁, h₂⟩ := Finset.mem_filter.mp hi
    have h : φ i ≤ φ (i + 1) := hmono r h₁ h₂ (hle i (Finset.mem_range.mp hm))
    rw [← abs_of_nonneg (sub_nonneg.mpr h)]
    dsimp only [φ]
    rw [← mul_sub, abs_mul]
    rcases hσ r with h | h <;> simp [h]
  have hu (i : ℕ) (hi : t i ∈ L) : |φ i| ≤ B := by
    have h := (PiLp.norm_apply_le (g (t i)) r).trans (hb _ hi)
    dsimp only [φ]
    rw [abs_mul]
    rcases hσ r with h' | h' <;> simpa [h', Real.norm_eq_abs] using h
  let M := inside m t L
  have h₁ := hu _ (Finset.mem_filter.mp (M.min'_mem hne)).2.1
  have h₂ := hu _ (Finset.mem_filter.mp (M.max'_mem hne)).2.2
  calc
    _ = ∑ i ∈ M, (φ (i + 1) - φ i) := Finset.sum_congr rfl he
    _ = ∑ i ∈ Finset.Icc (M.min' hne) (M.max' hne), (φ (i + 1) - φ i) :=
      Finset.sum_congr (inside_interval hc hle hne) fun _ _ ↦ rfl
    _ = φ (M.max' hne + 1) - φ (M.min' hne) :=
      Finset.sum_Icc_sub (M.min'_le _ (M.max'_mem hne)) φ
    _ ≤ 2 * B := by linarith [(abs_le.mp h₁).1, (abs_le.mp h₂).2]

/-- Lemma 8.4 (lem:obs-pieces, eq:obs-inside).
Use the sum of the coordinate distances as the first upper bound, then
sum the telescoping estimates over the q coordinates. -/
theorem inside_estimate (hB : 0 ≤ B) (hb : ∀ s ∈ L, ‖g s‖ ≤ B)
    (hc : Convex ℝ L) (hg : SignedMonotone g L)
    (hle : ∀ i < m, t i ≤ t (i + 1)) :
    ∑ i ∈ inside m t L, ‖g (t (i + 1)) - g (t i)‖ ≤
      ∑ r : Fin q, ∑ i ∈ inside m t L, |g (t (i + 1)) r - g (t i) r| ∧
    ∑ r : Fin q, ∑ i ∈ inside m t L, |g (t (i + 1)) r - g (t i) r| ≤ 2 * q * B := by
  constructor
  · rw [Finset.sum_comm (s := Finset.univ)]
    apply Finset.sum_le_sum
    intro i _
    change ‖g (t (i + 1)) - g (t i)‖ ≤ ∑ r : Fin q, ‖(g (t (i + 1)) - g (t i)) r‖
    rw [EuclideanSpace.norm_eq]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _⟩
  · calc
      _ ≤ ∑ _r : Fin q, 2 * B :=
        Finset.sum_le_sum fun r _ ↦ coordinate_sum hB hb hc hg hle r
      _ = _ := by simp; ring

/-- Lemma 8.4 (lem:obs-pieces, eq:obs-sample).
Split the sample sum into the disjoint interior step sets and the exits,
then charge at most 2B per exit. -/
theorem sample (hB : 0 ≤ B) (hb : ∀ s ∈ H, ‖g s‖ ≤ B)
    (hp : P ∈ Blocks.Part H) (hf : P.Finite)
    (hs : ∀ L ∈ P, Convex ℝ L ∧ SignedMonotone g L)
    (ht : ∀ i ≤ m, t i ∈ H) (hle : ∀ i < m, t i ≤ t (i + 1)) :
    ∑ i ∈ Finset.range m, ‖g (t (i + 1)) - g (t i)‖ ≤ 2 * (q + 1 : ℝ) * P.ncard * B := by
  classical
  let instP := hf.fintype
  let M := fun L : P ↦ inside m t L.val
  let d := fun i ↦ ‖g (t (i + 1)) - g (t i)‖
  have hu : (Finset.range m).filter (fun i ↦ ∃ L ∈ P, i ∈ inside m t L) =
      Finset.univ.biUnion M := by
    ext i
    rw [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨_, L, hL, hi⟩
      exact ⟨⟨L, hL⟩, Finset.mem_univ _, hi⟩
    · rintro ⟨L, _, hi⟩
      exact ⟨(Finset.mem_filter.mp hi).1, _, L.property, hi⟩
  have hd : (↑(Finset.univ : Finset P) : Set P).PairwiseDisjoint M := by
    intro L _ K _ hne
    apply Finset.disjoint_left.mpr
    intro i hL hK
    have h := (Finset.mem_filter.mp hL).2.1
    have h' := (Finset.mem_filter.mp hK).2.1
    exact hne (Subtype.ext ((hp.2 _ ((hp.1 _ L.property).1 h)).unique
      ⟨L.property, h⟩ ⟨K.property, h'⟩))
  have hi : (∑ L : P, ∑ i ∈ M L, d i) ≤ 2 * q * B * P.ncard := by
    calc
      _ ≤ ∑ _L : P, 2 * q * B := by
        apply Finset.sum_le_sum
        intro L _
        have hL := inside_estimate hB (fun s h ↦ hb s ((hp.1 _ L.property).1 h))
          (hs _ L.property).1 (hs _ L.property).2 hle
        exact hL.1.trans hL.2
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
          Nat.card_coe_set_eq, mul_comm]
  have he : (∑ i ∈ exits m t P, d i) ≤ 2 * B * P.ncard := by
    calc
      _ ≤ ∑ _i ∈ exits m t P, 2 * B := by
        apply Finset.sum_le_sum
        intro i hi
        have h := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        exact (norm_sub_le _ _).trans ((add_le_add (hb _ (ht _ h)) (hb _ (ht _ h.le))).trans_eq
          (two_mul B).symm)
      _ = 2 * B * (exits m t P).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := by
        have hc := exit_card hp hf (fun L hL ↦ (hs L hL).1) ht hle
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (mul_nonneg zero_le_two hB)
  calc
    _ = (∑ L : P, ∑ i ∈ M L, d i) + ∑ i ∈ exits m t P, d i := by
      have h := Finset.sum_filter_add_sum_filter_not (Finset.range m)
        (fun i ↦ ∃ L ∈ P, i ∈ inside m t L) d
      rw [hu, Finset.sum_biUnion hd] at h
      exact h.symm
    _ ≤ 2 * q * B * P.ncard + 2 * B * P.ncard := add_le_add hi he
    _ = _ := by ring

/-- Lemma 8.4 (lem:obs-pieces, part (iii)).
Use the supremum of the observation norms as B. The sample estimate and
the nonnegativity of the bound apply to the entire defining supremum. -/
theorem variation (hne : H.Nonempty) (hb : BddAbove ((fun t ↦ ‖g t‖) '' H))
    (hp : P ∈ Blocks.Part H) (hf : P.Finite)
    (hs : ∀ K ∈ P, Convex ℝ K ∧ SignedMonotone g K) :
    totalVariation H g ≤ ((2 * (q + 1 : ℝ) * P.ncard * peak g H : ℝ) : EReal) := by
  have bound (t : ℝ) (ht : t ∈ H) : ‖g t‖ ≤ peak g H :=
    le_csSup hb (mem_image_of_mem _ ht)
  have hB : 0 ≤ peak g H := by
    obtain ⟨t, ht⟩ := hne
    exact (norm_nonneg _).trans (bound t ht)
  apply sSup_le
  rintro v (rfl | ⟨m, t, ht, hle, rfl⟩)
  · exact_mod_cast (show 0 ≤ 2 * (q + 1 : ℝ) * P.ncard * peak g H by positivity)
  · apply EReal.coe_le_coe
    exact sample hB bound hp hf hs ht hle

#print axioms coordinate_sum
#print axioms inside_estimate
#print axioms sample
#print axioms variation

end DefinableGradient.Observations.Pieces
