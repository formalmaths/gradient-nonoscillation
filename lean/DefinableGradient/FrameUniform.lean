module

public import DefinableGradient.InverseColumns
import DefinableGradient.Rotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform metric bounds for Lemma 2.46

We evaluate the frame identity on the base and normal blocks. The resulting
quadratic bounds control the operator norms of the frame, the induced metric
and both inverses. No lower bound on the base dimension is needed.
-/

@[expose] public section
noncomputable section
open Set Matrix WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart
open Formula OMinimal

/-- Lemma 2.46 (eq:chart:block), evaluate a mixed Gram matrix as a pairing. -/
theorem frame_gram_form {d m k : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (M : Mat d) (N : Matrix (Fin d) (Fin k) ℝ) (u : Point m) (v : Point k) :
    ⟪toEuclideanLin A u, toEuclideanLin M (toEuclideanLin N v)⟫ =
      ⟪u, toEuclideanLin (Aᵀ * M * N) v⟫ := by
  have he : toEuclideanLin Aᵀ (toEuclideanLin M (toEuclideanLin N v)) =
      toEuclideanLin (Aᵀ * M * N) v := by
    apply WithLp.ofLp_injective
    change Aᵀ *ᵥ (M *ᵥ (N *ᵥ v.ofLp)) = (Aᵀ * M * N) *ᵥ v.ofLp
    rw [mulVec_mulVec, mulVec_mulVec]
  rw [← he, ← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right]

/-- Lemma 2.46 (nri:s2:frame), the lower quadratic bound passes to the pullback
because the derivative of the graph map does not decrease lengths. -/
theorem frame_pullback_lower {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    {M : Mat d} {c : ℝ} (hc : 0 < c) (ha : ∀ v, ‖v‖ ≤ ‖toEuclideanLin A v‖)
    (hM : ∀ z, c * ‖z‖ ^ 2 ≤ ⟪z, toEuclideanLin M z⟫) (u : Point m) :
    c * ‖u‖ ^ 2 ≤ ⟪u, toEuclideanLin (Aᵀ * M * A) u⟫ := by
  rw [← frame_gram_form]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ha u) 2)
    hc.le).trans (hM _)

/-- Lemma 2.46 (eq:chart:block), the quadratic identity for the full frame. -/
theorem frame_block_energy {m k : ℕ} (A : Matrix (Fin (m + k)) (Fin m) ℝ)
    (M : Mat (m + k)) (N : Matrix (Fin (m + k)) (Fin k) ℝ)
    (hs : Mᵀ = M) (ho : Aᵀ * M * N = 0) (hn : Nᵀ * M * N = 1)
    (u : Point m) (v : Point k) :
    let z := toEuclideanLin (columns A N) (concatenate u v)
    ⟪z, toEuclideanLin M z⟫ = ⟪u, toEuclideanLin (Aᵀ * M * A) u⟫ + ‖v‖ ^ 2 := by
  intro z
  have ho' : Nᵀ * M * A = 0 := by
    have h := congrArg Matrix.transpose ho
    rwa [transpose_mul, transpose_mul, transpose_transpose, hs,
      ← Matrix.mul_assoc, transpose_zero] at h
  unfold z
  rw [columns_action, map_add, inner_add_left, inner_add_right, inner_add_right,
    frame_gram_form, frame_gram_form, frame_gram_form, frame_gram_form,
    ho, ho', hn, Rotation.act_one, real_inner_self_eq_norm_sq]
  simp

/-- Lemma 2.46 (nri:s2:frame), the operator norm controls the quadratic form. -/
theorem frame_energy_upper {d : ℕ} {G : Mat d} {L : ℝ} (hg : ‖G‖ ≤ L) (v : Point d) :
    ⟪v, toEuclideanLin G v⟫ ≤ L * ‖v‖ ^ 2 := by
  calc
    _ ≤ ‖v‖ * ‖toEuclideanLin G v‖ := real_inner_le_norm _ _
    _ ≤ ‖v‖ * (L * ‖v‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (l2_opNorm_mulVec G v.ofLp).trans
        (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
    _ = _ := by ring

/-- Lemma 2.46 (it:chart:derivatives), a lower bound on the action of a
square matrix ensures that the inverse exists and has bounded norm. -/
theorem frame_inverse_bound {d : ℕ} (G : Mat d) {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ v : Point d, ‖v‖ ≤ L * ‖toEuclideanLin G v‖) :
    G.det ≠ 0 ∧ ‖G⁻¹‖ ≤ L := by
  have hi : Function.Injective (toEuclideanLin G) := by
    intro x y he
    have h := hl (x - y)
    rw [map_sub, he, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  have hi' : Function.Injective G.mulVec := by
    intro x y he
    have hh : toEuclideanLin G (toLp 2 x) = toEuclideanLin G (toLp 2 y) :=
      congrArg (toLp 2) he
    exact congrArg WithLp.ofLp (hi hh)
  have hu := (isUnit_iff_isUnit_det G).mp (mulVec_injective_iff_isUnit.mp hi')
  refine ⟨hu.ne_zero, ?_⟩
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hL
  intro x
  have h := hl (toEuclideanLin G⁻¹ x)
  rw [← Rotation.act_mul, mul_nonsing_inv G hu, Rotation.act_one] at h
  exact h

/-- Lemma 2.46 (it:chart:derivatives), a positive lower quadratic bound
yields the reciprocal bound on the norm of the inverse. -/
theorem frame_coercive_inverse {d : ℕ} (G : Mat d) {L : ℝ} (hL : 0 < L)
    (hl : ∀ v : Point d, L⁻¹ * ‖v‖ ^ 2 ≤ ⟪v, toEuclideanLin G v⟫) :
    G.det ≠ 0 ∧ ‖G⁻¹‖ ≤ L := by
  apply frame_inverse_bound G hL.le
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have h := (hl v).trans (real_inner_le_norm _ _)
  rw [inv_mul_le_iff₀ hL, sq, mul_left_comm L] at h
  exact le_of_mul_le_mul_left h (norm_pos_iff.mpr hv)

#print axioms frame_gram_form
#print axioms frame_pullback_lower
#print axioms frame_block_energy
#print axioms frame_energy_upper
#print axioms frame_inverse_bound
#print axioms frame_coercive_inverse


/-- Lemma 2.46 (nri:s2:frame), the pullback metric has norm at most λ³. -/
theorem frame_pullback_upper {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    {M : Mat d} {L : ℝ} (hL : 0 ≤ L) (hA : ‖A‖ ≤ L) (hM : ‖M‖ ≤ L) :
    ‖Aᵀ * M * A‖ ≤ L ^ 3 := by
  rw [show L ^ 3 = L * L * L by ring]
  refine (l2_opNorm_mul _ _).trans (mul_le_mul ?_ hA (norm_nonneg _) (by positivity))
  refine (l2_opNorm_mul _ _).trans (mul_le_mul ?_ hM (norm_nonneg _) hL)
  rwa [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]

/-- Lemma 2.46 (eq:chart:block), the two quadratic bounds on the full frame. -/
theorem frame_energy_bounds {m k : ℕ} (A : Matrix (Fin (m + k)) (Fin m) ℝ)
    (M : Mat (m + k)) (N : Matrix (Fin (m + k)) (Fin k) ℝ)
    (hs : Mᵀ = M) (ho : Aᵀ * M * N = 0) (hn : Nᵀ * M * N = 1)
    {L : ℝ} (hL : 1 ≤ L) (hg : ‖Aᵀ * M * A‖ ≤ L ^ 3)
    (hl : ∀ u, L⁻¹ * ‖u‖ ^ 2 ≤ ⟪u, toEuclideanLin (Aᵀ * M * A) u⟫)
    (z : Point (m + k)) :
    let y := toEuclideanLin (columns A N) z
    L⁻¹ * ‖z‖ ^ 2 ≤ ⟪y, toEuclideanLin M y⟫ ∧
      ⟪y, toEuclideanLin M y⟫ ≤ L ^ 3 * ‖z‖ ^ 2 := by
  obtain ⟨u, v, rfl⟩ : ∃ u : Point m, ∃ v : Point k, concatenate u v = z :=
    ⟨_, _, split_coords z⟩
  dsimp only
  rw [frame_block_energy A M N hs ho hn, Fourth.norm_cat, mul_add, mul_add]
  exact ⟨add_le_add (hl u) (mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ hL)),
    add_le_add (frame_energy_upper hg u) (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hL))⟩

#print axioms frame_pullback_upper
#print axioms frame_energy_bounds


/-- Lemma 2.46 (nri:s2:frame), quantitative matrix estimates with the
manuscript's common constant λ. -/
theorem frame_estimates {m k : ℕ} (A : Matrix (Fin (m + k)) (Fin m) ℝ)
    (M : Mat (m + k)) (N : Matrix (Fin (m + k)) (Fin k) ℝ) {L : ℝ} (h1 : 1 ≤ L)
    (hA : ‖A‖ ≤ L) (hl : ∀ v, ‖v‖ ≤ ‖toEuclideanLin A v‖) (hs : Mᵀ = M)
    (hM : ‖M‖ ≤ L) (hc : ∀ z, L⁻¹ * ‖z‖ ^ 2 ≤ ⟪z, toEuclideanLin M z⟫)
    (ho : Aᵀ * M * N = 0) (hn : Nᵀ * M * N = 1) :
    let S := columns A N
    let g := Aᵀ * M * A
    S.det * g.det ≠ 0 ∧ ‖S‖ ≤ L ^ 2 ∧ ‖S⁻¹‖ ≤ L ∧ ‖g‖ ≤ L ^ 3 ∧
      ‖g⁻¹‖ ≤ L ∧ ‖N‖ ≤ L ^ 2 := by
  intro S g
  have hL := zero_lt_one.trans_le h1
  have hg := frame_pullback_upper hL.le hA hM
  have hglo := frame_pullback_lower (inv_pos.mpr hL) hl hc
  obtain ⟨hdg, hgi⟩ := frame_coercive_inverse g hL hglo
  have he := frame_energy_bounds A M N hs ho hn h1 hg hglo
  have hslow : ∀ z, ‖z‖ ≤ L * ‖toEuclideanLin S z‖ := by
    intro z
    have h := (he z).1.trans (frame_energy_upper hM _)
    rw [inv_mul_le_iff₀ hL] at h
    apply le_of_sq_le_sq _ (by positivity)
    unfold S
    nlinarith only [h]
  obtain ⟨hds, hsi⟩ := frame_inverse_bound S hL.le hslow
  have hsup : ∀ z, ‖toEuclideanLin S z‖ ≤ L ^ 2 * ‖z‖ := by
    intro z
    have h := (hc _).trans (he z).2
    rw [inv_mul_le_iff₀ hL] at h
    apply le_of_sq_le_sq _ (by positivity)
    unfold S
    nlinarith only [h]
  refine ⟨mul_ne_zero hds hdg, ?_, hsi, hg, hgi, ?_⟩
  · rw [l2_opNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg L) hsup
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg L)
  intro x
  have h := hsup (concatenate (0 : Point m) x)
  have hz : ‖concatenate (0 : Point m) x‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Fourth.norm_cat, norm_zero]
    simp
  unfold S at h
  rw [columns_action, map_zero, zero_add, hz] at h
  exact h

/-- Lemma 2.46 (nri:s2:frame), the uniform algebraic bounds in
(it:chart:derivatives), valid also for a zero-dimensional base. -/
theorem frame_uniform (m : ℕ) (k : ℕ+) (K c C : ℝ) (hc : 0 < c) :
    ∃ H : ℝ, ∀ (A : Matrix (Fin (m + k.val)) (Fin m) ℝ) (M : Mat (m + k.val))
      (N : Matrix (Fin (m + k.val)) (Fin k) ℝ),
      ‖A‖ ≤ K → (∀ v, ‖v‖ ≤ ‖toEuclideanLin A v‖) → Mᵀ = M → ‖M‖ ≤ C →
      (∀ z, c * ‖z‖ ^ 2 ≤ ⟪z, toEuclideanLin M z⟫) →
      Aᵀ * M * N = 0 → Nᵀ * M * N = 1 →
      let S := columns A N
      let g := Aᵀ * M * A
      S.det * g.det ≠ 0 ∧ ‖S‖ + ‖S⁻¹‖ + ‖g‖ + ‖g⁻¹‖ ≤ H ∧ ‖N‖ ≤ H := by
  let L := max 1 (max K (max C c⁻¹))
  have h1 : 1 ≤ L := le_max_left _ _
  have hL := zero_lt_one.trans_le h1
  have hK : K ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hC : C ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hi : c⁻¹ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hc' : L⁻¹ ≤ c := by
    rw [inv_le_iff_one_le_mul₀ hL, mul_comm]
    exact (inv_le_iff_one_le_mul₀ hc).mp hi
  refine ⟨4 * L ^ 3, ?_⟩
  intro A M N hA hl hs hM hm ho hn
  have hmc : ∀ z, L⁻¹ * ‖z‖ ^ 2 ≤ ⟪z, toEuclideanLin M z⟫ :=
    fun z ↦ (mul_le_mul_of_nonneg_right hc' (sq_nonneg _)).trans (hm z)
  obtain ⟨hd, hS, hsi, hg, hgi, hN⟩ :=
    frame_estimates A M N h1 (hA.trans hK) hl hs (hM.trans hC) hmc ho hn
  have h12 : L ≤ L ^ 2 := by nlinarith
  have h23 : L ^ 2 ≤ L ^ 3 := by
    nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg L)]
  dsimp only
  exact ⟨hd, by linarith only [h12, h23, hS, hsi, hg, hgi],
    by linarith only [h1, h12, h23, hN]⟩

#print axioms frame_estimates
#print axioms frame_uniform

end DefinableGradient.NormalChart
