module

public import DefinableGradient.ExteriorVisitLimit

/-! # Access excludes a vanishing or nonzero profile limit -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.WidthVisits
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits

variable (C : Data) {a : Point C.m → ℝ} {W O : Set (Point C.m)}
    {K : ℝ} {u : ℝ → Point C.k}

/-- Lemma 4.2 (lem:exterior-visits). The radius is the positive
width times the norm of the rescaled profile. -/
theorem radius (ha : a ∈ C.accessed) (hu : ∀ t ∈ C.𝓙, u t = (a (C.B t))⁻¹ • C.n t)
    {t : ℝ} (ht : t ∈ C.𝓙) : C.ρ t = a (C.B t) * ‖u t‖ := by
  have hp := ha.1.1 _ (C.tube.1 (C.coords _ ht).1).1
  rw [(C.radii.2.2 _ ht).2,hu _ ht,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    mul_inv_cancel_left₀ hp.ne']

/-- Lemma 4.2 (lem:exterior-visits, after eq:exterior-bounded).
Access forces any limit of u to be nonzero. Continuity of normalization
there would give a limiting direction of the original normal coordinate. -/
theorem no_limit (ha : a ∈ C.accessed)
    (hu : ∀ t ∈ C.𝓙, u t = (a (C.B t))⁻¹ • C.n t)
    {G : Set ℝ} (hs : G ⊆ C.𝓙) {v : Point C.k} (hl : HasLimit C.𝓓 G u v) : False := by
  obtain ⟨l,_,hlp,_,_,hrec⟩ := ha.2
  have hv : v ≠ 0 := by
    rintro rfl
    apply hrec
    refine C.time.upward (hl l hlp) ?_ sdiff_subset
    rintro t ⟨ht,h⟩
    refine ⟨C.time.domain C.visits.1 (hs ht),fun ht' ↦ ?_⟩
    have hle := ht'.2.1
    rw [radius C ha hu (hs ht),mul_comm l] at hle
    rw [sub_zero] at h
    exact (mul_lt_mul_of_pos_left h (ha.1.1 _ (C.tube.1 (C.coords _ (hs ht)).1).1)).not_ge hle
  apply C.directionFailure
  refine ⟨unitMap v,norm_unitMap hv,?_⟩
  let N := fun z : Point C.k ↦ ‖z‖⁻¹ • z
  have hN : ContinuousAt N v :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hv)).smul continuousAt_id
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hN ε hε
  refine ⟨_,hl (min δ ‖v‖) (lt_min hδ (norm_pos_iff.mpr hv)),fun _ h ↦ hs h.1,?_⟩
  rintro t ⟨ht,h⟩
  have hn : u t ≠ 0 := by
    intro h0
    have h' := h.trans_le (min_le_right _ _)
    rw [h0,zero_sub,norm_neg] at h'
    exact lt_irrefl _ h'
  have h' : C.n t ≠ 0 := by
    intro h0
    exact hn (by rw [hu _ (hs ht),h0,smul_zero])
  have hp := ha.1.1 _ (C.tube.1 (C.coords _ (hs ht)).1).1
  have he : N (u t) = unitMap (C.n t) := by
    unfold N
    rw [hu _ (hs ht),norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,
      smul_smul,_root_.mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel₀ hp.ne',mul_one,
      unitMap_of_ne h']
  have hh := hd (show dist (u t) v < δ by
    rw [dist_eq_norm]
    exact h.trans_le (min_le_left _ _))
  rw [dist_eq_norm,he] at hh
  exact ⟨h',by rw [unitMap_of_ne hv]; exact hh⟩

#print axioms radius
#print axioms no_limit

end DefinableGradient.Excursions.WidthVisits
