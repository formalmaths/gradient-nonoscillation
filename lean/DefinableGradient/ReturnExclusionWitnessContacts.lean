module

public import DefinableGradient.ReturnExclusionWitnessFirst

/-! # A retained height and the two ordered contacts -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Return

variable {k : ℕ} {u : ℝ → ℝ} {ω : ℝ → Point k} {s₁ s₂ s₃ s₄ ρ : ℝ} {Δ : Set ℝ}
local notation "𝕍" => Icc (3 / 5 : ℝ) (9 / 10)

/-- Proposition 6.8 (prop:return, eq:return-discard and
eq:return-contacts). A retained height outside the image of all
discarded times works for both legs. Take the first contact with
this same height on each leg. -/
theorem contacts (h₁ : s₁ < s₂) (h₂ : s₂ ≤ s₃) (h₃ : s₃ < s₄)
    (hu : ∀ r ∈ Icc s₁ s₄, DifferentiableAt ℝ u r)
    (hω : ContinuousOn (deriv ω) (Icc s₁ s₄))
    (ha : u s₁ = 1 / 4) (hb : u s₂ = 1) (hc : u s₃ = 1) (hd : u s₄ = 1 / 4)
    (hρ : ρ < 1 / 25) (hint : (∫ r in s₁..s₄, ‖deriv ω r‖) < ρ / 4)
    (hΔ : Δ ⊆ 𝕍) (hvol : ENNReal.ofReal (3 / 20) < volume Δ) :
    let T := Icc s₁ s₂ ∪ Icc s₃ s₄
    ∃ v ∈ Δ, v ∉ u '' discard u ω T ∧ 1 / 4 < v ∧ v < 1 ∧
    ∃ c₁ ∈ Ioo s₁ s₂, ∃ c₂ ∈ Ioo s₃ s₄, c₁ < c₂ ∧
      IsLeast (Icc s₁ s₂ ∩ u ⁻¹' {v}) c₁ ∧ IsLeast (Icc s₃ s₄ ∩ u ⁻¹' {v}) c₂ ∧
      u c₁ = v ∧ 0 < deriv u c₁ ∧ ‖deriv ω c₁‖ ≤ |deriv u c₁| ∧
      u c₂ = v ∧ 0 < -deriv u c₂ ∧ ‖deriv ω c₂‖ ≤ |deriv u c₂| := by
  intro T
  have hleft := Icc_subset_Icc (le_refl s₁) (h₂.trans h₃.le)
  have hright := Icc_subset_Icc (h₁.le.trans h₂) (le_refl s₄)
  have harea := discard_bound (measurableSet_Icc.union measurableSet_Icc)
    ((h₁.trans_le h₂).trans h₃).le (union_subset hleft hright) hu hω
  have hlt : volume (u '' discard u ω T) < volume Δ :=
    harea.trans_lt ((ENNReal.ofReal_le_ofReal (by linarith : (∫ r in s₁..s₄, ‖deriv ω r‖) ≤
      3 / 20)).trans_lt hvol)
  obtain ⟨v,hv,haway⟩ := not_subset.mp (fun h ↦ hlt.not_ge (measure_mono h))
  have hlo : 1 / 4 < v := lt_of_lt_of_le (by norm_num : (1 : ℝ) / 4 < 3 / 5) (hΔ hv).1
  have hhi : v < 1 := lt_of_le_of_lt (hΔ hv).2 (by norm_num)
  have hg {I : Set ℝ} (hI : I ⊆ T) : v ∉ u '' discard u ω I :=
    fun h ↦ haway (image_mono (show discard u ω I ⊆ discard u ω T from
      fun _ h ↦ ⟨hI h.1,h.2⟩) h)
  have hu' : ContinuousOn u (Icc s₁ s₄) :=
    fun r hr ↦ (hu r hr).continuousAt.continuousWithinAt
  obtain ⟨c₁,hc₁,hm₁,he₁,hp₁,hω₁⟩ := first_contact (ε := 1) h₁ (hu'.mono hleft)
    (fun _ h ↦ hu _ (hleft h)) (by rw [ha,one_mul]; exact sub_neg.mpr hlo)
    (by rw [hb,one_mul]; exact sub_pos.mpr hhi) (hg subset_union_left)
  obtain ⟨c₂,hc₂,hm₂,he₂,hp₂,hω₂⟩ := first_contact (ε := -1) h₃ (hu'.mono hright)
    (fun _ h ↦ hu _ (hright h)) (by rw [hc,neg_one_mul]; exact neg_neg_of_pos (sub_pos.mpr hhi))
    (by rw [hd,neg_one_mul]; exact neg_pos.mpr (sub_neg.mpr hlo)) (hg subset_union_right)
  rw [one_mul] at hp₁
  rw [neg_one_mul] at hp₂
  exact ⟨v,hv,haway,hlo,hhi,c₁,hc₁,c₂,hc₂,(hc₁.2.trans_le h₂).trans hc₂.1,
    hm₁,hm₂,he₁,hp₁,hω₁,he₂,hp₂,hω₂⟩

#print axioms contacts


end DefinableGradient.Polar.Exclusion
