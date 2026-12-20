module

public import DefinableGradient.ExteriorVisitCost
public import DefinableGradient.ExteriorVisitDisk

/-! # Boundary visits at an accessed width -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.WidthVisits
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits

/-- Lemma 4.2(ii) (lem:exterior-visits, eq:exterior-return).
Apply the boundary order with tolerance one quarter on the disk,
then attain the minimum and use the reverse triangle inequality. -/
theorem disk_return (D : DiskVisits) (hp : previous D.toWidth) (hK : 2 ≤ D.K)
    {u : ℝ → Point D.k} (hu : EqOn u (profile D.toWidth) D.𝓙)
    {O : Set (Point D.m)} (hO : O ∈ D.family)
    {f : Point D.m → ℝ} (hf : D.S.DefScalar O f) :
    ∃ B ∈ D.𝓓, B ⊆ D.𝓙 ∩ D.B ⁻¹' O ∧
      ∀ s ∈ B, ∀ t ∈ B, s < t → Icc s t ⊆ B →
        ‖u s‖ = 1 → ‖u t‖ = 1 → (∀ v ∈ Icc s t, ‖u v‖ ≤ 1) →
        D.F (D.x s) ≤ f (D.B s) → f (D.B t) ≤ D.F (D.x t) →
        ∃ r : ℝ, IsLeast ((fun v ↦ ‖u v‖) '' Icc s t) r ∧ 1 / 2 < r := by
  obtain ⟨B,hB,hs,hcost⟩ := boundary_original D hp O hO f hf (1/4) (by norm_num)
  obtain ⟨V,hV,_,hinc,_⟩ := disk_inclusion D O hO (1/2) (by constructor <;> norm_num)
  have hr (x) (hx : x ∈ D.𝓙) (h : ‖u x‖ = 1) : D.ρ x = D.a (D.B x) := by
    have ha := D.width.2.1 _ (D.tube.1 (D.coords _ hx).1).1
    rw [hu hx,profile,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le] at h
    have he := congrArg (fun b ↦ D.a (D.B x) * b) h
    dsimp only at he
    rw [mul_inv_cancel_left₀ ha.ne',mul_one] at he
    exact (D.radii.2.2 x hx).2.trans he
  refine ⟨B ∩ V,D.time.inter hB hV,inter_subset_left.trans hs,?_⟩
  intro s hs' t ht hst hi hus hut hsup hes het
  have hj : Icc s t ⊆ D.𝓙 := (hi.trans inter_subset_left).trans (hs.trans inter_subset_left)
  have hl : Icc s t ⊆ B ∩ D.Ldisk := by
    intro v hv
    refine ⟨(hi hv).1,hinc ⟨(hi hv).2,?_⟩⟩
    rw [← hu (hj hv)]
    linarith only [hsup v hv,hK]
  have h₁ := left_mem_Icc.mpr hst.le
  have h₂ := right_mem_Icc.mpr hst.le
  have hdiam : Metric.diam (u '' Icc s t) ≤ 1/4 := by
    rw [(hu.mono hj).image_eq]
    exact (le_max_left _ _).trans (hcost s (hl h₁) t (hl h₂) hst.le hl
      (hr s (hj h₁) hus) (hr t (hj h₂) hut) hes het)
  have hcont : ContinuousOn u (Icc s t) :=
    (Cost.profile_continuous D.toWidth hj).congr (hu.mono hj)
  obtain ⟨v,hv,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨s,h₁⟩ hcont.norm
  refine ⟨‖u v‖,⟨⟨v,hv,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hmin hx
  · have hb := (isCompact_Icc.image_of_continuousOn hcont).isBounded
    have h := (Metric.dist_le_diam_of_mem hb (mem_image_of_mem u h₁)
      (mem_image_of_mem u hv)).trans hdiam
    rw [dist_eq_norm] at h
    have hlow : 3/4 ≤ ‖u v‖ := by
      linarith only [h,hus,norm_sub_norm_le (u s) (u v)]
    exact lt_of_lt_of_le (by norm_num) hlow

#print axioms disk_return

end DefinableGradient.Excursions.WidthVisits
