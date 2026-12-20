module

public import DefinableGradient.ExteriorCutsPuncture

/-! # High radial cuts with a recurrent lower region -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.Exterior
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits

variable (C : Data) {a b : Point C.m → ℝ} {l p c : ℝ} {D G : Set ℝ}

/-- Lemma 4.3(iv) (lem:exterior, it:exterior-high). Replace a possible
zero generator by an accessed one and use twice its upper access
threshold to obtain the recurrent complement. -/
theorem upper (hD : D ∈ C.exterior) (hne : C.accessed ≠ ∅) :
    ∃ b ∈ C.accessed, ∃ G ∈ C.𝓓, ∃ p : ℝ, 0 < p ∧ G ∩ C.cut b 1 ⊆ D ∧
      Recurrent C.J C.𝓓 (C.J \ C.cut b p) := by
  obtain ⟨_,a,ha,G,hG,hsub⟩ := hD
  have h : ∃ b ∈ C.accessed, G ∩ C.cut b 1 ⊆ D := by
    rcases ha with rfl|ha
    · obtain ⟨b,hb⟩ := Set.ne_empty_iff_nonempty.mp hne
      rw [C.cut_zero] at hsub
      exact ⟨b,hb,fun _ ht ↦ hsub ⟨ht.1,ht.2.1⟩⟩
    exact ⟨a,ha,hsub⟩
  obtain ⟨b,hb,hs⟩ := h
  obtain ⟨l,p,_,hp,_,hr⟩ := hb.2
  refine ⟨b,hb,G,hG,2*p,by positivity,hs,?_⟩
  have hJ : C.cut b (2*p) ⊆ C.J := fun _ ht ↦ C.time.domain C.visits.1 ht.1
  unfold Recurrent
  rw [sdiff_sdiff_cancel_left hJ]
  intro hcut
  apply hr
  refine C.time.upward hcut ?_ sdiff_subset
  intro t ht
  refine ⟨hJ ht,fun ht' ↦ ?_⟩
  have hpos := hb.1.1 _ (C.tube.1 (C.coords _ ht.1).1).1
  exact (mul_lt_mul_of_pos_right (show p < 2*p by linarith) hpos).not_ge (ht.2.trans ht'.2.2)

/-- Lemma 4.3(iv) (lem:exterior, it:exterior-high). The same rescaling
ensures inclusion at c and recurrence below one sixteenth. -/
theorem high (hD : D ∈ C.exterior) (hc : 0 < c) (hne : C.accessed ≠ ∅) :
    ∃ a ∈ C.accessed, ∃ G ∈ C.𝓓, G ∩ C.cut a c ⊆ D ∧
      Recurrent C.J C.𝓓 (C.J \ C.cut a (1 / 16)) := by
  obtain ⟨b,hb,G,hG,p,hp,hs,hr⟩ := upper C hD hne
  let L := 16*p + c⁻¹
  have hL : 0 < L := by unfold L; positivity
  have h₁ : 1 ≤ c*L := by
    unfold L
    rw [mul_add,mul_inv_cancel₀ hc.ne']
    exact le_add_of_nonneg_left (by positivity)
  have h₂ : p ≤ 1/16*L := by unfold L; linarith [inv_pos.mpr hc]
  have cut {r s : ℝ} (h : r ≤ s * L) :
      C.cut (fun x ↦ L * b x) s ⊆ C.cut b r := by
    intro t ht
    refine ⟨ht.1,?_⟩
    have hpos := hb.1.1 _ (C.tube.1 (C.coords _ ht.1).1).1
    exact (mul_le_mul_of_nonneg_right h hpos.le).trans
      ((mul_assoc _ _ _).trans_le ht.2)
  refine ⟨_,scale C hb hL,G,hG,fun _ ht ↦ hs ⟨ht.1,cut h₁ ht.2⟩,?_⟩
  intro hbad
  apply hr
  exact C.time.upward hbad (fun _ ht ↦ ⟨ht.1,fun h ↦ ht.2 ⟨h.1,fun h' ↦ h.2 (cut h₂ h')⟩⟩)
    sdiff_subset

#print axioms upper
#print axioms high

end DefinableGradient.Excursions.Exterior
