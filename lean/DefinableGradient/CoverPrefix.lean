module

public import DefinableGradient.DecayAtEndpoint
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Coordinate projection from the prefix inequalities in Lemma 2.37 -/

@[expose] public section
noncomputable section
open Set WithLp
namespace DefinableGradient.Cover

/-- Lemma 2.37 (pre:cover). Permute the coordinates in B into the initial block. -/
theorem prefix_permutation {n j : ℕ} (hj : j ≤ n) (B : Finset (Fin n)) (hb : B.card = j) :
    ∃ P : Point n ≃ₗᵢ[ℝ] Point n, ∀ v : Point n,
      ‖toLp 2 (fun i : Fin j ↦ (P v) (i.castLE hj))‖ ^ 2 = ∑ i ∈ B, v i ^ 2 := by
  let e : Fin j ≃ B := (Finset.equivFinOfCardEq hb).symm
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hj)
    (fun i ↦ (e i).val) (Fin.castLE_injective hj) (Subtype.val_injective.comp e.injective)
  let P : Point n ≃ₗᵢ[ℝ] Point n := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm
  have hP (v : Point n) (i : Fin j) : P v (i.castLE hj) = v (e i) := by
    change v (σ (i.castLE hj)) = v (e i)
    rw [hσ]
  refine ⟨P, fun v ↦ ?_⟩
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, hP]
  exact (e.sum_comp (fun i ↦ v i.val ^ 2)).trans (Finset.sum_coe_sort B (fun i ↦ v i ^ 2))

#print axioms prefix_permutation

/-- Lemma 2.37 (pre:cover), the prefix squared norm recurrence at eq:graph-step. -/
theorem prefix_succ {n : ℕ} (z : Point n) (i : Fin n) :
    ‖toLp 2 (fun t : Fin (i.val + 1) ↦ z (t.castLE i.isLt))‖ ^ 2 =
      ‖toLp 2 (fun t : Fin i.val ↦ z (t.castLE i.isLt.le))‖ ^ 2 + z i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

#print axioms prefix_succ

/-- Lemma 2.37 (pre:cover), eq:graph-step. The extra coordinate contributes
at most its square on B and at most zero elsewhere after rescaling. -/
theorem prefix_step {n : ℕ} (B : Finset (Fin n)) (z : Point n)
    {K : ℝ} (hK : 0 ≤ K) (i : Fin n)
    (hl : i ∉ B → |z i| ≤ K * ‖toLp 2 (fun t : Fin i.val ↦ z (t.castLE i.isLt.le))‖) :
    ‖toLp 2 (fun t : Fin (i.val + 1) ↦ z (t.castLE i.isLt))‖ ^ 2 / (1 + K ^ 2) ^ (i.val + 1) -
      ‖toLp 2 (fun t : Fin i.val ↦ z (t.castLE i.isLt.le))‖ ^ 2 / (1 + K ^ 2) ^ i.val ≤
      if i ∈ B then z i ^ 2 else 0 := by
  rw [prefix_succ]
  let a := ‖toLp 2 (fun t : Fin i.val ↦ z (t.castLE i.isLt.le))‖
  let L := 1 + K ^ 2
  have hL : 1 ≤ L := le_add_of_nonneg_right (sq_nonneg K)
  have hp := zero_lt_one.trans_le hL
  have he : (a ^ 2 + z i ^ 2) / L ^ (i.val + 1) - a ^ 2 / L ^ i.val =
      (z i ^ 2 - (K * a) ^ 2) / L ^ (i.val + 1) := by
    rw [pow_succ L i.val, ← mul_div_mul_right (a ^ 2) (L ^ i.val) hp.ne', ← sub_div]
    congr 1
    unfold L
    ring
  rw [he]
  split
  · have hv : z i ^ 2 - (K * a) ^ 2 ≤ z i ^ 2 := sub_le_self _ (sq_nonneg _)
    exact (div_le_div_of_nonneg_right hv (by positivity)).trans
      (div_le_self (sq_nonneg _) (one_le_pow₀ hL))
  · next h =>
    have hs := (sq_le_sq₀ (abs_nonneg (z i)) (mul_nonneg hK (norm_nonneg _))).mpr (hl h)
    rw [sq_abs] at hs
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (by positivity)

#print axioms prefix_step

/-- Lemma 2.37 (pre:cover), telescope eq:graph-step from the zero prefix
through the entire ambient vector. -/
theorem prefix_sum {n : ℕ} (B : Finset (Fin n)) (z : Point n)
    {K : ℝ} (hK : 0 ≤ K)
    (hl : ∀ i : Fin n, i ∉ B → |z i| ≤ K * ‖toLp 2 (fun t : Fin i.val ↦ z (t.castLE i.isLt.le))‖) :
    ‖z‖ ^ 2 / (1 + K ^ 2) ^ n ≤ ∑ i ∈ B, z i ^ 2 := by
  let q (m : ℕ) := if h : m ≤ n then
    ‖toLp 2 (fun t : Fin m ↦ z (t.castLE h))‖ ^ 2 / (1 + K ^ 2) ^ m else 0
  have h₀ : q 0 = 0 := by simp [q, EuclideanSpace.norm_sq_eq]
  have hn : q n = ‖z‖ ^ 2 / (1 + K ^ 2) ^ n := by
    unfold q
    rw [dite_eq_left le_rfl]
    rfl
  calc
    _ = q n - q 0 := by rw [hn, h₀, sub_zero]
    _ = ∑ i : Fin n, (q (i.val + 1) - q i.val) := by
      rw [← Finset.sum_range_sub q n, ← Fin.sum_univ_eq_sum_range]
    _ ≤ ∑ i : Fin n, if i ∈ B then z i ^ 2 else 0 := by
      apply Finset.sum_le_sum
      intro i _
      unfold q
      rw [dite_eq_left (show i.val + 1 ≤ n from i.isLt), dite_eq_left i.isLt.le]
      exact prefix_step B z hK i (hl i)
    _ = _ := by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

#print axioms prefix_sum

/-- Lemma 2.37 (pre:cover), eq:graph-prefix through the inverse Lipschitz
estimate. Enlarge F to j coordinates and take C = √((1 + K²)^n). -/
theorem prefix_projection {n j : ℕ} (hj : j < n) {E : Set (Point n)} {F : Finset (Fin n)}
    (hf : F.card ≤ j) {K : ℝ} (hK : 0 ≤ K)
    (hl : ∀ x ∈ E, ∀ y ∈ E, ∀ i : Fin n, i ∉ F →
      |x i - y i| ≤ K * ‖toLp 2 (fun t : Fin i.val ↦ (x - y) (t.castLE i.isLt.le))‖) :
    ∃ (P : Point n ≃ₗᵢ[ℝ] Point n) (C : ℝ), 0 ≤ C ∧ ∀ x ∈ E, ∀ y ∈ E,
      ‖P x - P y‖ ≤ C * ‖toLp 2 (fun i : Fin j ↦ (P x - P y) (i.castLE hj.le))‖ := by
  obtain ⟨B,hFB,_,hb⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ F) hf
    (by simpa using hj.le)
  obtain ⟨P,hP⟩ := prefix_permutation hj.le B hb
  refine ⟨P, Real.sqrt ((1 + K ^ 2) ^ n), Real.sqrt_nonneg _, ?_⟩
  intro x hx y hy
  have hs := prefix_sum B (x - y) hK (fun i hi ↦ hl x hx y hy i (fun h ↦ hi (hFB h)))
  rw [← hP] at hs
  rw [← map_sub]
  apply le_of_sq_le_sq _ (by positivity)
  rw [P.norm_map, mul_pow, Real.sq_sqrt (by positivity), mul_comm]
  exact (div_le_iff₀ (by positivity)).mp hs

#print axioms prefix_projection

end DefinableGradient.Cover
