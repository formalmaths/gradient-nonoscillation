module

public import DefinableGradient.ExteriorVisitReturn
public import DefinableGradient.ExteriorVisitDirection

/-! # The two consequences of disk work for excursions -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.WidthVisits
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits

/-- Lemma 4.2 (lem:exterior-visits). Use the same anchored chart to
obtain the bounded work on G and the return estimate on all sections. -/
theorem disk_data (D : Disk) (hp : previous D.toWidth) (hK : 2 ≤ D.K)
    {u : ℝ → Point D.k} (hu : EqOn u (profile D.toWidth) D.𝓙)
    {G : Set ℝ} (hg : ∀ t ∈ G, ‖u t‖ ≤ D.K - 1) :
    (∃ B₁ ∈ D.𝓓, B₁ ⊆ D.𝓙 ∧ ∃ w : ℝ → ℝ, Bornology.IsBounded (w '' (G ∩ B₁)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ B₂ ∈ D.𝓓, B₂ ⊆ B₁ ∧
        ∀ s ∈ G ∩ B₂, ∀ t ∈ G ∩ B₂, s ≤ t → Icc s t ⊆ G ∩ B₂ →
          w t - w s ≤ ε - (16 : ℝ)⁻¹ * Metric.diam (u '' Icc s t)) ∧
    ∀ O ∈ D.family, ∀ f : Point D.m → ℝ, D.S.DefScalar O f →
    ∃ B ∈ D.𝓓, B ⊆ D.𝓙 ∩ D.B ⁻¹' O ∧
      ∀ s ∈ B, ∀ t ∈ B, s < t → Icc s t ⊆ B →
        ‖u s‖ = 1 → ‖u t‖ = 1 → (∀ v ∈ Icc s t, ‖u v‖ ≤ 1) →
        D.F (D.x s) ≤ f (D.B s) → f (D.B t) ≤ D.F (D.x t) →
        ∃ r : ℝ, IsLeast ((fun v ↦ ‖u v‖) '' Icc s t) r ∧ 1 / 2 < r := by
  obtain ⟨A,hA⟩ := anchored D
  subst D
  exact ⟨disk_cost (diskVisits A) hp hu hg,
    fun _ hO _ hf ↦ disk_return (diskVisits A) hp hK hu hO hf⟩

variable (C : Data) {a : Point C.m → ℝ} {W O : Set (Point C.m)}
    {K : ℝ} {u : ℝ → Point C.k}

/-- Lemma 4.2 (lem:exterior-visits). If G were late, apply the
block limit to G intersected with the common bounded-work domain.
This contradicts failure of a limiting normal direction. -/
theorem not_late (ha : a ∈ C.accessed)
    (hu : ∀ t ∈ C.𝓙, u t = (a (C.B t))⁻¹ • C.n t)
    {G : Set ℝ} (hg : ∀ t ∈ G, ‖u t‖ ≤ K - 1)
    {B₁ : Set ℝ} {w : ℝ → ℝ} (h₁ : B₁ ∈ C.𝓓) (hs : B₁ ⊆ C.𝓙)
    (hw : Bornology.IsBounded (w '' (G ∩ B₁)))
    (hcost : ∀ ε : ℝ, 0 < ε → ∃ B₂ ∈ C.𝓓, B₂ ⊆ B₁ ∧
      ∀ s ∈ G ∩ B₂, ∀ t ∈ G ∩ B₂, s ≤ t → Icc s t ⊆ G ∩ B₂ →
        w t - w s ≤ ε - (16 : ℝ)⁻¹ * Metric.diam (u '' Icc s t)) :
    G ∉ C.𝓓 := by
  intro hG
  have hb : Bornology.IsBounded (u '' (G ∩ B₁)) := by
    refine (Metric.isBounded_closedBall (x := 0) (r := K-1)).subset ?_
    rintro _ ⟨t,ht,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hg t ht.1
  obtain ⟨v,hl⟩ := bounded_limit C h₁ hw hb hcost hG
  exact no_limit C ha hu (inter_subset_right.trans hs) hl

#print axioms disk_data
#print axioms not_late

end DefinableGradient.Excursions.WidthVisits
