module

public import DefinableGradient.PolarHeightBound

/-! # Uniform flatness in the polar cylinder -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Height
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open FrameRows ExteriorOrder

variable (C : Excursions.Data) {t : ℝ} {y : Point C.m}

open FrameCalc FrameSmooth
variable {Ξ : Mat C.k} {S : Matrix (Fin C.k) (Fin C.m) ℝ}

/-- Theorem 4.8 (nri:polar, eq:polar-flat). Take the limit of the
kd entries on the polar family of Lemma 4.4 using Lemma 3.5. -/
theorem matrix_limits :
    ∃ (Ξ : Mat C.k) (S : Matrix (Fin C.k) (Fin C.m) ℝ),
      ∀ τ : ℝ, 0 < τ → ∃ V ∈ C.polarFamily, ∀ z ∈ V,
        ‖transverse C (fstCoord C.m 1 z) - Ξ‖ +
          ‖jacobian C.h (fstCoord C.m 1 z) - S‖ < τ := by
  let a := C.k.val * C.k.val
  let b := C.k.val * C.m
  have hn := Nat.add_pos_left (Nat.mul_pos C.k.pos C.k.pos) b
  have ht := (polar_tests_original C).1
  have hD := (small C).1
  have hu := ht.supersets _ hD _ hD _ Subset.rfl ht.base (inter_subset_left.trans hD.1)
  obtain ⟨v,hv⟩ := ht.convergence (q := ⟨a+b,hn⟩) hu _ (pair_bound C) (pair_def C)
  change Point (a+b) at v
  let p := fstCoord a b v
  let q := last a b v
  refine ⟨readMatrix _ _ p,readMatrix _ _ q,?_⟩
  intro τ hτ
  obtain ⟨V,hV,h⟩ := hv _ (show 0 < τ / 4 by positivity)
  refine ⟨V,hV,?_⟩
  intro z hz
  let F := transverse C (fstCoord C.m 1 z)
  let J := jacobian C.h (fstCoord C.m 1 z)
  have hb : ‖pair C z - v‖ ≤ τ / 4 := (h z (hV.1 hz) hz).trans_eq (mul_one _)
  have hv' : v = concatenate p q := (split_coords v).symm
  rw [hv',pair,Fourth.cat_sub] at hb
  have h₁ : ‖flatten F - p‖ ≤ τ / 4 := (Fourth.norm_first _ _).trans hb
  have h₂ : ‖flatten J - q‖ ≤ τ / 4 := by
    refine le_trans ?_ hb
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),Fourth.norm_cat]
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact (add_le_add ((decode F p).trans h₁) ((decode J q).trans h₂)).trans_lt (by linarith)

/-- Theorem 4.8 (nri:polar, eq:polar-flat). Apply the uniform test
with radius H+1 and evaluate its flag at the centre. -/
theorem flat : ∃ (Ξ : Mat C.k) (S : Matrix (Fin C.k) (Fin C.m) ℝ),
    ∀ τ : ℝ, 0 < τ → ∃ B ∈ C.exterior, B ⊆ C.positiveTimes ∧
      ∀ t ∈ B, ∀ y : Point C.m, ‖y - C.B t‖ ≤ C.H * C.ρ t →
        y ∈ C.U ∧ ‖transverse C y - Ξ‖ + ‖jacobian C.h y - S‖ < τ := by
  obtain ⟨A,R,h⟩ := matrix_limits C
  refine ⟨A,R,?_⟩
  intro τ hτ
  obtain ⟨V,hv,he⟩ := h τ hτ
  have hR : 1 < C.H + 1 := by linarith [C.bounds.1]
  obtain ⟨D,hD,k,hp,_,hu⟩ := (polar_tests_original C).2.1 _ hR V hv.2.1
  refine ⟨_,(exterior_original C).1.1.inter hD hv.2.2,inter_subset_left.trans hp,?_⟩
  intro t ht y hy
  obtain ⟨hr,h₀,h₁,h₂⟩ := PolarTests.centre C hR (hp ht.1)
  have hk := (hu t ht.1 _ _ hr h₀ h₁ h₂).2.mp ht.2.2
  have hs := hy.trans (mul_le_mul_of_nonneg_right (by linarith : C.H ≤ C.H+1) hr.le)
  obtain ⟨hU,htest⟩ := hu t ht.1 y _ hr hs h₁ h₂
  have hh := he _ (htest.mpr hk)
  rw [fstCoord_concat] at hh
  exact ⟨hU,hh⟩

#print axioms matrix_limits
#print axioms flat

end DefinableGradient.Polar.Height
