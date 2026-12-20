module

public import DefinableGradient.CapPairEstimate

/-! # The label cylinder as a differential row domain -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Control
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Levels.Choice WithLp
variable (B : Sections)
local notation "μ" => B.C.m + 1
local notation "κ" => B.C.k.val
local notation "ℓ" => (Subtype.mk μ (Nat.succ_pos _) : ℕ+)
local notation "κ₂" => (Subtype.mk (κ + κ) (Nat.add_pos_left B.C.k.pos _) : ℕ+)

open Cap.Endpoint

/-- Lemma 5.8 (lem:cap-controls, eq:cap-band-rows). Restrict σ to the
cylinder over G and use the single coordinate of ℝ¹ for its label. -/
theorem sigma_data {G : Set (Point μ)} (hg : G ∈ B.C.polarFamily)
    (ho : IsOpen G) (hs : G ⊆ B.O) :
    let Z := {z : Point 1 | z 0 ∈ Ioo 0 B.radius}
    let F := fun p : Point μ × Point 1 ↦ B.σ (p.1,p.2 0)
    Z.Nonempty ∧ Bornology.IsBounded Z ∧ B.C.S.DefSet Z ∧ IsOpen (G ×ˢ Z) ∧
    B.C.S.DefSet ((fun x ↦ concatenate x.1 x.2) '' (G ×ˢ Z)) ∧
    ContDiffOn ℝ 1 F (G ×ˢ Z) ∧ DefPairMap B.C.S (G ×ˢ Z) F ∧
    Bornology.IsBounded (F '' (G ×ˢ Z)) ∧
    DefPairMap B.C.S (G ×ˢ Z) (fun _ ↦ singletonCoord (2 * (κ : ℝ))) := by
  intro Z F
  have hT := (polar_tests_original B.C).1
  have hd := (hT.members _ hg).2
  obtain ⟨_,_,hc,hσ,hm,_⟩ := B.regular
  have hp := (packed (j := ℓ) (l := B.C.k) (hT.members _ B.base.1).2 hσ).2
  let D := tube (j := ℓ) G B.radius
  have hD : B.C.S.DefSet D :=
    ((first μ 1).mem (Nat.succ_pos _) (Nat.succ_pos _) hd).conj
      ((second μ 1 0).inSet B.C.S (convex_Ioo _ _))
  have he {l : ℕ} {f : Point (μ + 1) → Point l}
      (hf : B.C.S.DefMap D f) : DefPairMap B.C.S (G ×ˢ Z)
        (fun p ↦ f (concatenate p.1 p.2)) := by
    unfold DefPairMap
    unfold OMinimal.DefMap at hf
    refine Eq.mp (congrArg (fun A : Set (Point (μ + 1 + l)) ↦ B.C.S.DefSet A) ?_) hf
    symm
    ext x
    constructor
    · rintro ⟨⟨y,z⟩,h,rfl⟩
      refine ⟨concatenate y z,?_,rfl⟩
      change readPair (concatenate y z) ∈ G ×ˢ Ioo 0 B.radius
      simp only [readPair,fstCoord_concat,last_concat]
      exact ⟨h.1,h.2⟩
    · rintro ⟨z,hz,rfl⟩
      refine ⟨(fstCoord μ 1 z,last μ 1 z),hz,?_⟩
      exact congrArg (fun u ↦ concatenate u (f u)) (split_coords (n := μ) (m := 1) z)
  have hdF : DefPairMap B.C.S (G ×ˢ Z) F := by
    have h := he (B.C.S.defMap_subset (Nat.succ_pos _) B.C.k.pos hp hD
      (fun _ hz ↦ ⟨hs hz.1,hz.2⟩))
    change DefPairMap B.C.S (G ×ˢ Z)
      (fun p ↦ B.σ (readPair (concatenate p.1 p.2))) at h
    simpa only [readPair,fstCoord_concat,last_concat] using h
  have hP : ContDiff ℝ 1 (fun p : Point μ × Point 1 ↦ (p.1,p.2 0)) :=
    contDiff_fst.prodMk (contDiff_euclidean.mp contDiff_snd 0)
  obtain ⟨s,hs₁,hs₂⟩ := exists_between B.size.1
  refine ⟨⟨singletonCoord s,hs₁,hs₂⟩,?_,(coord 0).inSet B.C.S (convex_Ioo _ _),
    ho.prod ?_,?_,(hc.of_le (by norm_num)).comp hP.contDiffOn (fun _ h ↦ ⟨hs h.1,h.2⟩),
    hdF,?_,?_⟩
  · refine isBounded_iff_forall_norm_le.mpr ⟨B.radius,fun z hz ↦ ?_⟩
    have he' : Barrier.scalarIsometry (z 0) = z := by
      ext i
      exact congrArg (fun j ↦ z j) (Subsingleton.elim 0 i)
    exact (congrArg norm he'.symm).trans_le
      ((Barrier.scalarIsometry.norm_map _).trans_le
        ((Real.norm_of_nonneg hz.1.le).trans_le hz.2.le))
  · exact isOpen_Ioo.preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).continuous
  · refine Eq.mp (congrArg (fun A : Set (Point (μ + 1)) ↦ B.C.S.DefSet A) ?_) hD
    symm
    ext x
    constructor
    · rintro ⟨⟨y,z⟩,h,rfl⟩
      change readPair (concatenate y z) ∈ G ×ˢ Ioo 0 B.radius
      simp only [readPair,fstCoord_concat,last_concat]
      exact ⟨h.1,h.2⟩
    · exact fun h ↦ ⟨(fstCoord μ 1 x,last μ 1 x),h,split_coords x⟩
  · refine isBounded_iff_forall_norm_le.mpr ⟨1,?_⟩
    rintro _ ⟨⟨y,z⟩,h,rfl⟩
    exact (hm (show (y,z 0) ∈ B.O ×ˢ Ioo 0 B.radius from ⟨hs h.1,h.2⟩)).1.le
  · apply he (f := fun _ ↦ singletonCoord (2 * (κ : ℝ)))
    apply map_of_test
    exact ((first _ 1).mem (Nat.succ_pos _) (Nat.succ_pos _) hD).conj
      ((second _ 1).eq (Formula.const _).single B.C.S)

#print axioms sigma_data

end DefinableGradient.Bands.Control
