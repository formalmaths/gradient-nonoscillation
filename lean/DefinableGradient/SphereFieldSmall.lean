module

public import DefinableGradient.SphereFieldEntries

/-! # The polar parameter tends to zero -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Comparison
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {n : ℕ} {u : Point n → Point (C.m + 1)} {z : Point n → Point C.k}
  {p : Point (C.m + 1) × Point C.k}

open InnerProductSpace
variable {m k : ℕ}

/-- Lemma 4.7 (lem:sphere-field). Sum the scalar entry estimates
from Lemma 4.4 to bound the operator norm of s DN. -/
theorem frame_small {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ C.polarFamily, ∀ y ∈ V,
      y (Fin.last C.m) * ‖fderiv ℝ C.N (fstCoord C.m 1 y)‖ ≤ ε := by
  let d := (C.m + C.k.val) * C.k.val
  have hd : 0 < d := Nat.mul_pos (dim C.m C.k).pos C.k.pos
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  let δ := ε / d
  have hh (F : Finset (Fin d)) : ∃ V ∈ C.polarFamily, ∀ y ∈ V, ∀ i ∈ F, ∀ b : Point C.m,
      y (Fin.last C.m) * ‖flatten (fderiv ℝ C.N (fstCoord C.m 1 y) b) i‖ ≤ δ * ‖b‖ := by
    induction F using Finset.induction_on with
    | empty => exact ⟨_,radius_member C one_pos,by simp⟩
    | @insert i F _ ih =>
      obtain ⟨V,hv,h⟩ := ih
      obtain ⟨W,hw,h'⟩ := small_coordinate C i (div_pos hε hd')
      refine ⟨_,(PolarTests.complete C).inter_mem hv hw,?_⟩
      rintro y ⟨hy,hy'⟩ j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact h' _ hy'
      exact h _ hy _ hj
  obtain ⟨V,hv,h⟩ := hh Finset.univ
  refine ⟨_,hv,?_⟩
  intro y hy
  let s := y (Fin.last C.m)
  let D := fderiv ℝ C.N (fstCoord C.m 1 y)
  have hs : 0 < s := (hv.1 hy).2
  change s * ‖D‖ ≤ ε
  rw [← le_div_iff₀' hs]
  apply ContinuousLinearMap.opNorm_le_bound _ (div_pos hε hs).le
  intro b
  rw [div_mul_eq_mul_div,le_div_iff₀' hs]
  calc
    s * ‖D b‖ ≤ s * ‖flatten (D b)‖ := mul_le_mul_of_nonneg_left (norm_flat _) hs.le
    _ ≤ s * ∑ i : Fin d, ‖flatten (D b) i‖ := by
      apply mul_le_mul_of_nonneg_left _ hs.le
      rw [EuclideanSpace.norm_eq]
      exact Real.sqrt_le_iff.mpr ⟨by positivity,
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _⟩
    _ ≤ ∑ _i : Fin d, δ * ‖b‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi ↦ h y hy i hi b
    _ = ε * ‖b‖ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,← mul_assoc,δ,mul_div_cancel₀ _ hd'.ne']

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-small). Use sχ ≤ s^β,
the small radius, and the preceding frame estimate. -/
theorem alpha_small {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ C.polarFamily, ∀ y ∈ V, alpha C y ≤ ε := by
  have hβ : 0 < (C.β : ℝ) := by exact_mod_cast C.flow.hβ.1
  have hβ' : (C.β : ℝ) ≤ 1 := by exact_mod_cast C.flow.hβ.2
  obtain ⟨V,hv,h⟩ := frame_small C (half_pos hε)
  have hr := radius_member C (Real.rpow_pos_of_pos (half_pos hε) (C.β : ℝ)⁻¹)
  refine ⟨_,(PolarTests.complete C).inter_mem hv hr,?_⟩
  rintro y ⟨hy,hy',hr'⟩
  change Point (C.m + 1) at y
  let s := y (Fin.last C.m)
  have hs : 0 < s := hy'.2
  have hsn : s ≤ ‖y‖ := le_trans (le_abs_self s) (PiLp.norm_apply_le y (Fin.last C.m))
  have hl : s * ‖y‖ ^ ((C.β : ℝ)-1) ≤ ε/2 := by
    refine (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hs hsn (sub_nonpos.mpr hβ')) hs.le).trans ?_
    rw [mul_comm,Real.rpow_sub_one hs.ne',div_mul_cancel₀ _ hs.ne']
    exact (Real.rpow_le_rpow hs.le hr'.le hβ.le).trans_eq
      (Real.rpow_inv_rpow (half_pos hε).le hβ.ne')
  rw [alpha,mul_add]
  exact (add_le_add hl (h y hy)).trans_eq (add_halves ε)

#print axioms frame_small
#print axioms alpha_small

end DefinableGradient.Polar.Comparison
