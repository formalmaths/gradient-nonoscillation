module

public import DefinableGradient.PolarOrderPath

/-! # The admissible polar disk and unit sphere -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.ExteriorOrder
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {O : Set (Point (C.m + 1))} {s t : ℝ}

/-- Theorem 4.8 (nri:polar), the compact, nonempty, definable K
and the projection formula at unit vectors. -/
theorem unit_data : (unitSet C).Nonempty ∧ IsCompact (unitSet C) ∧ C.S.DefSet (unitSet C) ∧
    ∀ z ∈ unitSet C, ∀ v, toEuclideanLin (1 - vecMulVec z.ofLp z.ofLp) v = project z v := by
  let e := EuclideanSpace.basisFun (Fin C.k) ℝ
  let i : Fin C.k := ⟨0,C.k.pos⟩
  refine ⟨⟨e i,e.norm_eq_one i⟩,?_,?_,?_⟩
  · simpa only [Metric.sphere,dist_zero_right,unitSet] using
      (isCompact_sphere (0 : Point C.k) 1)
  · apply iff_test ((ProfileJet.inner_term (identity C.k.val)
      (identity C.k.val)).eq (Formula.const 1) C.S)
    intro z
    rw [real_inner_self_eq_norm_sq]
    exact sq_eq_one_iff.trans (or_iff_left (by linarith [norm_nonneg z]))
  intro z hz v
  change ‖z‖ = 1 at hz
  simpa only [one_smul,hz,Real.one_rpow] using
    (Comparison.at_scaled (v := v) hz (one_pos : (0 : ℝ) < 1))

/-- Theorem 4.8 (nri:polar). Restrict the actual energy graph to 𝒪.
The ambient disk is open, while the profile itself lies on K. -/
theorem energy :
    IsOpen (domain C) ∧ C.S.DefSet (joint '' domain C) ∧
      ContDiffOn ℝ 1 L.f (domain C) ∧ Bornology.IsBounded (L.f '' domain C) ∧
      C.S.DefSet ((fun p ↦ concatenate (joint p) (singletonCoord (L.f p))) '' domain C) := by
  obtain ⟨hs,ho⟩ := small C
  obtain ⟨hd,hg⟩ := Comparison.potential_def C L
  obtain ⟨hc,hb⟩ := Comparison.potential C L
  have hp := Nat.add_pos_left (Nat.succ_pos C.m) C.k.val
  refine ⟨(Comparison.disk_open C).2.inter (ho.prod isOpen_univ),?_,
    hc.mono inter_subset_left,hb.subset (image_mono inter_subset_left),?_⟩
  · have h : Test C.S (fun x ↦ x ∈ joint '' disk C) := hd
    apply iff_test (h.conj ((first _ _).mem hp (Nat.succ_pos _) hs.2.1))
    intro x
    constructor
    · rintro ⟨⟨p,hp',rfl⟩,hy⟩
      rw [joint,fstCoord_concat] at hy
      exact ⟨p,⟨hp',hy,mem_univ _⟩,rfl⟩
    rintro ⟨p,hp',rfl⟩
    exact ⟨⟨p,hp'.1,rfl⟩,by rw [joint,fstCoord_concat]; exact hp'.2.1⟩
  have h : Test C.S (fun x ↦ x ∈
    (fun p ↦ concatenate (joint p) (singletonCoord (L.f p))) '' disk C) := hg
  apply iff_test (h.conj (((first _ _).lift 1).mem (Nat.add_pos_left hp _)
    (Nat.succ_pos _) hs.2.1))
  intro x
  constructor
  · rintro ⟨⟨p,hp',rfl⟩,hy⟩
    simp only [joint,fstCoord_concat] at hy
    exact ⟨p,⟨hp',hy,mem_univ _⟩,rfl⟩
  rintro ⟨p,hp',rfl⟩
  exact ⟨⟨p,hp'.1,rfl⟩,by simpa only [joint,fstCoord_concat] using hp'.2.1⟩

#print axioms unit_data
#print axioms energy

end DefinableGradient.Polar.ExteriorOrder
