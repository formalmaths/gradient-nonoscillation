module

public import DefinableGradient.AnnulusHit

/-! # Removing the bad bases and controlling the width -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Annulus
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) {q : ℕ+} {j : Point (C.m + 1) → Point q}
    {D G : Set ℝ} {O E Z : Set (Point (C.m + 1))}
    {A W : Set (Point C.m)} {a : Point C.m → ℝ}

/-- Lemma 4.9 (lem:annulus-transfer, after eq:annulus-hit). A retained
bad section contradicts the buffered cut. Exclude the remaining bases
using the small-dimension clause of the complete open type. -/
theorem good_bases (ha : a ∈ C.accessed) (hG : G ∈ C.𝓓)
    (hz : G ∩ C.cut a (1 / 8) ⊆ D ∩ C.Q ⁻¹' Z)
    (hr : Recurrent C.J C.𝓓 (C.J \ C.cut a (1 / 16)))
    (hA : A ∈ C.baseFamily) (hc : ContDiffOn ℝ 3 a A) (hZ : Z ∈ C.polarFamily) :
    A \ bad C A Z a ∈ C.baseFamily := by
  obtain ⟨hS,W,hs,_,hw,hd,θ,_,hθ,hbad⟩ := bad_choice C ha hA hZ
  have hwa : W ⊆ A := fun _ h ↦ (hs h).1
  have hn : W ∉ C.baseFamily := by
    intro hW
    obtain ⟨t,⟨ht,hj,hb⟩,he⟩ := hit C ha hG hr hW (hc.continuousOn.mono hwa)
      hθ.continuousOn (fun b h ↦ (hbad b h).1)
    have h := hbad _ hb
    have hl : (1/8 : ℝ) ≤ θ (C.B t) := le_trans (by norm_num) h.1.1
    have hQ : C.Q t ∈ Z := (hz ⟨ht,hj,
      (mul_le_mul_of_nonneg_right hl (ha.1.1 _ (hW.1 hb)).le).trans_eq he.symm⟩).2
    change pair (C.B t) (C.ρ t) ∈ Z at hQ
    rw [he] at hQ
    exact h.2 hQ
  have hnw := (C.complete W hw).1.resolve_left (fun h ↦ hn ⟨hwa.trans hA.1,hw,h⟩)
  have hsmall := (C.complete _ (C.S.difference hS hw)).2 hd
  refine ⟨sdiff_subset.trans hA.1,C.S.difference hA.2.1 hS,
    C.time.upward (C.time.inter hA.2.2 (C.time.inter hnw hsmall)) ?_
      (fun _ ht ↦ C.time.domain C.visits.1 ht.1)⟩
  rintro t ⟨⟨ht,hb⟩,h₁,h₂⟩
  exact ⟨ht,hb,fun h ↦ h₂.2 ⟨ht,h,fun hw' ↦ h₁.2 ⟨ht,hw'⟩⟩⟩

/-- Lemma 4.9 (lem:annulus-transfer, eq:annulus-restriction and
eq:annulus-ready). Pass to the actual restricted chart and its trace
family. Intersect the small derivative set with the good bases and
take the interior. -/
theorem ready (ha : a ∈ C.accessed) (hG : G ∈ C.𝓓)
    (hz : G ∩ C.cut a (1 / 8) ⊆ D ∩ C.Q ⁻¹' Z)
    (hr : Recurrent C.J C.𝓓 (C.J \ C.cut a (1 / 16))) (hZ : Z ∈ C.polarFamily) :
    ∃ A ∈ C.baseFamily, IsOpen A ∧ ContDiffOn ℝ 3 a A ∧
    ∃ W ∈ C.baseFamily, IsOpen W ∧ W ⊆ A \ bad C A Z a ∧
      ∀ b ∈ W, ‖fderiv ℝ a b‖ ≤ 1 ∧
        ∀ v ∈ Icc (3/5 : ℝ) (9/10), pair b (v * a b) ∈ Z := by
  have hm := (access C).2
  obtain ⟨A,hA,ho,hc,hcol⟩ := WidthVisits.smooth C ha hm
  have hg := good_bases C ha hG hz hr hA hc hZ
  let F := WidthVisits.width C ha hm hA ho hc hcol
  have he : F.family = {E ∈ C.baseFamily | E ⊆ A} :=
    WidthVisits.family_eq C ha hm hA ho hc hcol
  have h := clearance_original F
  obtain ⟨V,hV,hv⟩ := h.2.2.1.2.2 1 one_pos
  have hgf : A \ bad C A Z a ∈ F.family := by rw [he]; exact ⟨hg,sdiff_subset⟩
  have hw := h.1.interior_mem (h.1.inter_mem hgf hV)
  rw [he] at hw
  refine ⟨A,hA,ho,hc,_,hw.1,isOpen_interior,interior_subset.trans inter_subset_left,?_⟩
  intro b hb
  obtain ⟨⟨hbA,hn⟩,hbV⟩ := interior_subset hb
  refine ⟨?_,fun v hv' ↦ by_contra fun hn' ↦ hn ⟨hbA,v,hv',hn'⟩⟩
  exact (hv b hbA hbV).trans_eq (one_mul _)

#print axioms good_bases
#print axioms ready

end DefinableGradient.Lift.Annulus
