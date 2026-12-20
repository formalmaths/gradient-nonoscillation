module

public import DefinableGradient.PolarOrderLevel

/-! # The sphere as a comparison profile -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.ExteriorOrder
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {O : Set (Point (C.m + 1))} {s t : ℝ}

/-- Theorem 4.8 (nri:polar). The two comparison inequalities
follow from the error identities and the common estimate in 4.7(v). -/
theorem rows :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∀ ε : ℝ, 0 < ε → ∃ V ∈ family C,
      ∀ z ∈ sphere C, z.1 ∈ V →
        max ‖L.Y z + toEuclideanLin (L.gbar z.1)⁻¹ (L.q z)‖
          ‖L.a z.1 • L.Z z + (L.a z.1)⁻¹ • L.p z‖ ≤
        ε * ‖(L.a z.1)⁻¹ • L.p z‖ + κ * L.a z.1 * ‖fderiv ℝ L.ψ z.1 (L.Y z)‖ := by
  obtain ⟨κ,hκ,W,_,hw,_,he⟩ := Comparison.estimates C L
  refine ⟨κ,hκ,?_⟩
  intro ε hε
  obtain ⟨V,hv,hs,h⟩ := he ε hε
  refine ⟨V,⟨hv,hs.trans hw⟩,?_⟩
  intro z hz hy
  obtain ⟨hp,hq⟩ := L.errors z hz
  have ha := (Comparison.radius_data C L).2.1 _ hz.1.1
  nth_rw 1 [hp]
  rw [hq,neg_smul,neg_add_cancel_comm,neg_add_cancel_comm,
    norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le,← mul_assoc ε]
  exact (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))).trans (h _ hz hy)

/-- Theorem 4.8 (nri:polar). Use Lemma 3.21 on the sphere levels,
then instantiate Setting 3.26 with the actual polar packet and field. -/
def comparison : Levels.Comparison :=
  let h := rows C L
  let hs := (small C).1
  let P := level C L
  { toProfile := DiskWork.selected P
    T := family C
    family := complete C
    slow := fun _ ↦ slow C L
    pDim := ⟨(C.m + C.k.val) * C.k.val + (C.m + 1),Nat.add_pos_right _ (Nat.succ_pos _)⟩
    L := h.choose
    constant := h.choose_spec.1
    ψ := L.ψ
    packet := ⟨(Comparison.packet_smooth C L).mono hs.1,Comparison.packet_bound C L,
      C.S.defMap_subset (Nat.succ_pos _) (Nat.add_pos_right _ (Nat.succ_pos _))
        (Comparison.packet_def C L) hs.2.1 hs.1⟩
    Y := L.Y
    Z := L.Z
    tangent := fun z hz ↦ ((unit_data C).2.2.2 z.2 hz.2.2 (L.Z z)).trans
      (tangency C L z ⟨hz.1.1,hz.2.2⟩).1
    visits := fun V ↦ P.DK ∩ (V ×ˢ unitSet C)
    restriction := fun _ _ ↦ rfl
    p := fun z ↦ ‖fderiv ℝ L.ψ z.1 (L.Y z)‖
    speed := fun _ _ ↦ rfl
    inequalities := by
      intro ε hε
      obtain ⟨V,hv,hh⟩ := h.choose_spec.2 ε hε
      exact ⟨V,hv,fun z hz ↦ hh z ⟨hz.1.1.1,hz.2.2⟩ hz.2.1⟩ }

#print axioms rows
#print axioms comparison

end DefinableGradient.Polar.ExteriorOrder
