module

public import DefinableGradient.CapObserveSections

/-! # The remaining pair blocks and the square root of the rank -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Control
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Levels.Choice WithLp
variable (B : Sections)
local notation "μ" => B.C.m + 1
local notation "κ" => B.C.k.val
local notation "ℓ" => (Subtype.mk μ (Nat.succ_pos _) : ℕ+)
local notation "κ₂" => (Subtype.mk (κ + κ) (Nat.add_pos_left B.C.k.pos _) : ℕ+)

/-- Lemma 5.8 (lem:cap-controls, eq:cap-observed). Cauchy–Schwarz
for the r pair blocks, using r ≤ ℓ also for an empty sum. -/
theorem pair_sum {r : ℕ} (hr : r ≤ (μ)) (b : Fin r → ℝ) :
    (2 * B.C.H * ∑ i, b i)^2 ≤
      ∑ i, (2 * B.C.H * Real.sqrt (B.C.m + 1 : ℝ) * b i)^2 := by
  have h : (∑ i, b i)^2 ≤ (r : ℝ) * ∑ i, (b i)^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) b
  have h' : (r : ℝ) ≤ (B.C.m + 1 : ℝ) := by exact_mod_cast hr
  simp only [mul_pow,← Finset.mul_sum,Real.sq_sqrt (show 0 ≤ (B.C.m + 1 : ℝ) by positivity)]
  rw [mul_assoc ((2 : ℝ)^2 * B.C.H^2)]
  exact mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_right h' (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))) (by positivity)

/-- Lemma 5.8 (lem:cap-controls, eq:cap-observations). Append the r
pairs scaled by 2H√ℓ. The previous five blocks retain their bounds. -/
theorem pair_blocks {V : Set (Point μ)} (hv : V ∈ B.C.polarFamily)
    (ho : IsOpen V) {q : ℕ+} {f : Point μ → Point q}
    (hf : Bornology.IsBounded (f '' V) ∧ B.C.S.DefMap V f ∧ ContDiffOn ℝ 1 f V)
    {r : ℕ} (hr : r ≤ (μ)) {G : Set (Point μ)} (hs : V ⊆ G)
    (γ : Fin r → Point μ → Point (κ + κ))
    (hγ : ∀ i, B.C.S.DefMap G (γ i) ∧ ContDiffOn ℝ 1 (γ i) G ∧
      ∀ y ∈ G, pairs B y (γ i y)) :
    ∃ (p : ℕ+) (g : Point μ → Point p), p.val = q.val + 2 * κ * r ∧
      (Bornology.IsBounded (g '' V) ∧ B.C.S.DefMap V g ∧ ContDiffOn ℝ 1 g V) ∧
      ∀ y ∈ V, ∀ v, ‖fderiv ℝ f y v‖ ≤ ‖fderiv ℝ g y v‖ ∧
        2 * B.C.H * ∑ i, ‖fderiv ℝ (γ i) y v‖ ≤ ‖fderiv ℝ g y v‖ := by
  have h (i) : Bornology.IsBounded (γ i '' V) ∧ B.C.S.DefMap V (γ i) ∧
      ContDiffOn ℝ 1 (γ i) V := by
    refine ⟨?_,B.C.S.defMap_subset (Nat.succ_pos _) (Nat.add_pos_left B.C.k.pos _)
      (hγ i).1 ((polar_tests_original B.C).1.members _ hv).2 hs,(hγ i).2.1.mono hs⟩
    refine isBounded_iff_forall_norm_le.mpr ⟨2,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    nlinarith [pairs_norm B ((hγ i).2.2 y (hs hy))]
  let c := 2 * B.C.H * Real.sqrt (B.C.m + 1 : ℝ)
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg zero_le_two (zero_le_one.trans B.C.bounds.1))
    (Real.sqrt_nonneg _)
  have h' (i) := scale_block (p := κ₂) ho (h i) hc
  obtain ⟨p,g,hp,hg,he⟩ := append_blocks (p := q) (Nat.succ_pos _) ho hf
    (fun _ ↦ κ₂) (fun i y ↦ c • γ i y) (fun i ↦ (h' i).1)
  refine ⟨p,g,?_,hg,fun y hy v ↦ ?_⟩
  · rw [hp,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    change q.val + r * (κ + κ) = _
    ring
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [he y hy v]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [he y hy v]
    refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _))
    apply (pair_sum B hr (fun i ↦ ‖fderiv ℝ (γ i) y v‖)).trans_eq
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) ((h' i).2 y hy v).symm

#print axioms pair_sum
#print axioms pair_blocks

end DefinableGradient.Bands.Control
