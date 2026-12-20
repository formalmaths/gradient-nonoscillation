module

public import DefinableGradient.PolarHeightShift

/-! # Complete open type and clearance of the shifted base -/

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

variable {E : Set (Point (C.m + 1))} {τ : ℝ}

variable {φ : ℝ → Point (C.m + 1)}

/-- Theorem 4.8 (nri:polar). The entire half-radius ball at ϕ lies
in the testing box of Lemma 4.4 with R = H+1. -/
theorem ball_test (hg : good C E ∈ C.exterior)
    (hφ : ∀ t ∈ good C E, φ t = concatenate (base C t) (singletonCoord (C.ρ t))) :
    ∀ A : Set (Point (C.m + 1)), C.S.DefSet A →
    ∃ D ∈ C.exterior, ∃ k : Bool, D ⊆ good C E ∧
      (dimension A < ((C.m + 1 : ℕ) : EReal) → k = false) ∧
      ∀ t ∈ D, ∀ y, ‖y - φ t‖ ≤ C.ρ t / 2 → (y ∈ A ↔ k = true) := by
  intro A ha
  have hH := C.bounds.1
  have hR : 1 < C.H + 1 := by linarith
  obtain ⟨D,hD,k,hp,hd,h⟩ := (polar_tests_original C).2.1 _ hR A ha
  refine ⟨_,(exterior_original C).1.1.inter hD hg,k,inter_subset_right,hd,?_⟩
  intro t ht y hy
  obtain ⟨⟨b,s⟩,rfl⟩ := (splitHomeo C.m).surjective y
  rw [hφ t ht.2] at hy
  change ‖concatenate b (singletonCoord s) - concatenate (base C t) (singletonCoord (C.ρ t))‖ ≤ _
    at hy
  rw [Fourth.cat_sub] at hy
  have hb := (Fourth.norm_first _ _).trans hy
  have hs := (chart_second_bound _ _).trans hy
  have hs' : |s - C.ρ t| ≤ C.ρ t / 2 := by
    refine le_trans ?_ hs
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (singletonCoord s - singletonCoord (C.ρ t)) 0
  have hr : 0 < C.ρ t := (hp ht.1).2
  obtain ⟨h₁,h₂⟩ := abs_le.mp hs'
  have h₃ : ‖b - C.B t‖ ≤ (C.H + 1) * C.ρ t := by
    refine (norm_sub_le_norm_sub_add_norm_sub b (base C t) (C.B t)).trans ?_
    linarith [(horizontal C (hp ht.1)).1]
  have h₄ : C.ρ t / (C.H + 1) ≤ s := by
    apply (div_le_iff₀ (zero_lt_one.trans hR)).mpr
    nlinarith
  exact (h t ht.1 b s (by linarith) h₃ h₄ (by nlinarith)).2

/-- Theorem 4.8 (nri:polar). The centre decides every definable
test, and walls miss the half-radius ball on a late set. -/
theorem type_and_walls (h : ∀ A : Set (Point (C.m + 1)), C.S.DefSet A →
    ∃ D ∈ C.exterior, ∃ k : Bool, D ⊆ good C E ∧
      (dimension A < ((C.m + 1 : ℕ) : EReal) → k = false) ∧
      ∀ t ∈ D, ∀ y, ‖y - φ t‖ ≤ C.ρ t / 2 → (y ∈ A ↔ k = true)) :
    CompleteOpenType C.S C.J C.exterior C.J φ ∧ ∀ A : Set (Point (C.m + 1)), IsWall C.S A →
      ∃ D ∈ C.exterior, D ⊆ good C E ∧ ∀ t ∈ D, C.ρ t / 2 ≤ Metric.infDist (φ t) A := by
  have ht := (exterior_original C).1.1
  constructor
  · intro A ha
    obtain ⟨D,hD,k,hs,hd,hq⟩ := h A ha
    have hk (t) (hb : t ∈ D) : φ t ∈ A ↔ k = true := by
      have hr : 0 < C.ρ t := (hs hb).1.1.2
      exact hq t hb _ (by rw [sub_self,norm_zero]; positivity)
    have hno (hn : k = false) : C.J \ (C.J ∩ φ ⁻¹' A) ∈ C.exterior := by
      refine ht.upward hD ?_ sdiff_subset
      intro t hb
      exact ⟨ht.domain hD hb,fun hh ↦ by simpa [hn] using (hk t hb).mp hh.2⟩
    refine ⟨?_,fun h' ↦ hno (hd h')⟩
    cases h' : k with
    | false => exact Or.inr (hno h')
    | true => exact Or.inl (ht.upward hD
        (fun t hb ↦ ⟨ht.domain hD hb,(hk t hb).mpr h'⟩) inter_subset_left)
  intro A ha
  obtain ⟨D,hD,k,hs,hd,hq⟩ := h A ha.2.2.1
  refine ⟨D,hD,hs,?_⟩
  intro t hb
  apply (Metric.le_infDist ha.1).mpr
  intro y hy
  by_contra! hn
  rw [dist_comm,dist_eq_norm] at hn
  have hk := (hq t hb y hn.le).mp hy
  simp [hd ha.2.2.2] at hk

#print axioms ball_test
#print axioms type_and_walls

end DefinableGradient.Polar.Height
