module

public import DefinableGradient.AnnulusFrame

/-! # The weighted block and the prescribed observation -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Annulus
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) {q : ℕ+} {j : Point (C.m + 1) → Point q}
    {D G : Set ℝ} {O E Z : Set (Point (C.m + 1))}
    {A W : Set (Point C.m)} {a : Point C.m → ℝ}

/-- Lemma 4.9 (lem:annulus-transfer, eq:annulus-input). The weighted
block of the packet in 4.7 on the truncated open domain. -/
theorem weight_data (hE : E ∈ C.polarFamily) (hs : E ⊆ Polar.smallDomain C) :
    let f := fun y : Point (C.m + 1) ↦ ‖y‖ ^ ((C.β : ℝ) - 1) • y
    Bornology.IsBounded (f '' E) ∧ C.S.DefMap E f ∧ ContDiffOn ℝ 1 f E := by
  let L := Polar.canonicalField C
  let p : ℕ+ := ⟨C.m + 1,Nat.succ_pos _⟩
  let d := (C.m + C.k.val) * C.k.val
  have he (y) (hy : y ∈ E) : Formula.last d p (L.ψ y) = ‖y‖ ^ ((C.β : ℝ) - 1) • y := by
    erw [L.packet _ (hE.1 hy),last_concat]
  have ht : E ⊆ Weight.V p := fun y hy ↦
    (Polar.Comparison.radius_data C L).2.2.2 _ (hE.1 hy)
  refine ⟨?_,?_,?_⟩
  · obtain ⟨K,hK⟩ := (Polar.Comparison.packet_bound C L).exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨K,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    have h := hK _ (mem_image_of_mem L.ψ (hs hy))
    rw [L.packet _ (hE.1 hy)] at h
    exact (chart_second_bound _ _).trans h
  · have h := C.S.defMap_subset p.pos p.pos (Weight.psi_definable C.S p C.β C.flow.hβ)
      hE.2.1 ht
    rw [Weight.extend_psi] at h
    exact h
  have hc : ContDiff ℝ 1 (Formula.last d p) := (unpack d p).contDiff.snd
  exact (hc.comp_contDiffOn (((Polar.Comparison.packet_smooth C L).mono hE.1).of_le
    (by norm_num))).congr (fun y hy ↦ (he y hy).symm)

/-- Lemma 4.9 (lem:annulus-transfer, eq:annulus-input). Form 𝔒 and
the first 2p+d²+q coordinates of the observation. -/
theorem input_data (hO : O ∈ C.polarFamily) (ho : IsOpen O)
    (hj : ContDiffOn ℝ 1 j O) (hb : Bornology.IsBounded (j '' O)) (hd : C.S.DefMap O j) :
    let V := O ∩ Polar.smallDomain C
    V ∈ C.polarFamily ∧ Bornology.IsBounded V ∧ IsOpen V ∧
    Bornology.IsBounded (input C j '' V) ∧ C.S.DefMap V (input C j) ∧
    ContDiffOn ℝ 1 (input C j) V := by
  intro V
  have hp := Nat.succ_pos C.m
  have hV : V ∈ C.polarFamily :=
    (polar_tests_original C).1.inter_mem hO (Polar.ExteriorOrder.small C).1
  have hbV : Bornology.IsBounded V := (bounded C).subset inter_subset_right
  have hi : C.S.DefMap V id := by
    apply map_of_test
    exact ((first _ _).mem (Nat.add_pos_left hp _) hp hV.2.1).conj
      ((second _ _).eq (first _ _) C.S)
  have h₁ := append hp (f := id) ⟨by simpa using hbV,hi,contDiffOn_id⟩
    (frame_data C hV.2.1 hV.1)
  have h₂ := append hp h₁ (weight_data C hV inter_subset_right)
  refine ⟨hV,hbV,ho.inter (Polar.ExteriorOrder.small C).2,?_⟩
  exact append hp h₂ (g := j) ⟨hb.subset (image_mono inter_subset_left),
    C.S.defMap_subset hp q.pos hd hV.2.1 inter_subset_left,hj.mono inter_subset_left⟩

#print axioms weight_data
#print axioms input_data

end DefinableGradient.Lift.Annulus
