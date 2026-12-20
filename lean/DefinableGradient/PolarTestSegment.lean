module

public import DefinableGradient.PolarTestFamily

/-! # The polar half-segment -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.PolarTests
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits FrameWeighted

variable (C : Data) {A Y : Set (Point (C.m + 1))} {j : Point (C.m + 1) → ℝ}
    {e : Point (C.m + 1)} {ε σ t : ℝ}

/-- Lemma 4.4 (lem:polar-type, eq:polar-segment). A selected
test contains the half-radius balls by the polar boxes at R = 2 on an exterior member. -/
theorem selected (ha : A ∈ C.polarFamily) :
    ∃ D ∈ C.exterior, D ⊆ C.positiveTimes ∧ ∀ t ∈ D, ∀ q : Point (C.m + 1),
      ‖q - C.Q t‖ ≤ C.ρ t / 2 → q ∈ A ∧ q (Fin.last C.m) ≤ 2*C.ρ t := by
  obtain ⟨D,hD,k,hp,_,h⟩ := uniform_test C (R := 2) (by norm_num) ha.2.1
  have htime := (exterior_original C).1.1
  obtain ⟨u,hu,hua⟩ := ne_empty_iff_nonempty.mp
    (fun he ↦ htime.proper (he ▸ htime.inter hD ha.2.2))
  obtain ⟨hr,h₀,h₁,h₂⟩ := centre C (R := 2) (by norm_num) (hp hu)
  have hk := (h u hu _ _ hr h₀ h₁ h₂).2.mp hua.2
  refine ⟨D,hD,hp,?_⟩
  intro t ht q hq
  obtain ⟨⟨b,s⟩,rfl⟩ := (splitHomeo C.m).surjective q
  change ‖concatenate b (singletonCoord s) - concatenate (C.B t) (singletonCoord (C.ρ t))‖ ≤ _
    at hq
  rw [Fourth.cat_sub] at hq
  have hb := (Fourth.norm_first _ _).trans hq
  have hs := (chart_second_bound _ _).trans hq
  have hs' : |s - C.ρ t| ≤ C.ρ t / 2 := by
    refine le_trans ?_ hs
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (singletonCoord s - singletonCoord (C.ρ t)) 0
  have hr : 0 < C.ρ t := (hp ht).2
  obtain ⟨h₁,h₂⟩ := abs_le.mp hs'
  have hu : s ≤ 2 * C.ρ t := by linarith
  refine ⟨(h t ht b s (by linarith) (by linarith) (by linarith) hu).2.mpr hk,?_⟩
  have he : concatenate b (singletonCoord s) (Fin.last C.m) = s := Fin.append_right _ _ (0 : Fin 1)
  exact he.trans_le hu

/-- Lemma 4.4 (lem:polar-type, eq:polar-segment). Apply the test to
the intersection of the signed derivative set and a neighbourhood
of the limiting value. The segment direction is always positive. -/
theorem segment (ha : A ∈ C.polarFamily) (he : ‖e‖ = 1) :
    ∃ t ∈ C.positiveTimes, ∀ v ∈ Icc (0 : ℝ) (1/2),
      C.Q t + (C.ρ t * v) • e ∈ A ∧
      (C.Q t + (C.ρ t * v) • e) (Fin.last C.m) ≤ 2*C.ρ t := by
  obtain ⟨D,hD,hp,h⟩ := selected C ha
  obtain ⟨t,ht⟩ := ne_empty_iff_nonempty.mp (show D ≠ ∅ from
    fun h' ↦ (exterior_original C).1.1.proper (h' ▸ hD))
  refine ⟨t,hp ht,?_⟩
  intro v hv
  apply h t ht
  have hr : 0 < C.ρ t := (hp ht).2
  rw [add_sub_cancel_left,norm_smul,he,mul_one,Real.norm_of_nonneg (mul_nonneg hr.le hv.1)]
  linarith [mul_le_mul_of_nonneg_left hv.2 hr.le]

#print axioms selected
#print axioms segment

end DefinableGradient.Excursions.PolarTests
