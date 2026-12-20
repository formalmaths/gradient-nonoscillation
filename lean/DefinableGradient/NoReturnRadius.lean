module

public import DefinableGradient.NoReturnScalars
public import DefinableGradient.TransferBase
public import DefinableGradient.InverseVariation

/-! # The half-infimum radius on the disk -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Barrier.NoReturn
open NormalChart OMinimal Formula Minimum

open TransferBase
variable (C : Normal)

/-- Lemma 2.59 (nri:s2:noreturn), nri:s2:radius, with both fixed entries
in the infimum even when the complement of the disk is empty. -/
def radius (b : Point C.m) :=
  sInf ({1, (1 + ‖C.N b‖)⁻¹ * ‖C.P b‖} ∪
    (fun z ↦ ‖concatenate b (0 : Point C.k) - z‖) '' (disk C)ᶜ) / 2

/-- Lemma 2.59 (nri:s2:noreturn). Separate the second entry from the
capped distance by the defining greatest-lower-bound property. -/
theorem radius_eq (b : Point C.m) :
    radius C b = min (cappedDistance (disk C) (concatenate b (0 : Point C.k)))
      (‖C.P b‖ / (1 + ‖C.N b‖)) / 2 := by
  let p := concatenate b (0 : Point C.k)
  let r := ‖C.P b‖ / (1 + ‖C.N b‖)
  let A := ({1,r} : Set ℝ) ∪ (fun z ↦ ‖p - z‖) '' (disk C)ᶜ
  have hb : BddBelow A := by
    refine ⟨0,?_⟩
    rintro t ((rfl|he)|⟨z,_,rfl⟩)
    · exact zero_le_one
    · rw [mem_singleton_iff] at he
      exact he.symm ▸ (show 0 ≤ r by unfold r; positivity)
    · exact norm_nonneg _
  rw [radius,← div_eq_inv_mul]
  congr 1
  change sInf A = min (cappedDistance (disk C) p) r
  apply le_antisymm
  · exact le_min ((le_cap _ _ _).mpr ⟨csInf_le hb (Or.inl (Or.inl rfl)),fun z hz ↦
      csInf_le hb (Or.inr ⟨z,hz,rfl⟩)⟩) (csInf_le hb (Or.inl (Or.inr rfl)))
  have h := (le_cap (disk C) p _).mp le_rfl
  apply le_csInf (show A.Nonempty from ⟨1,Or.inl (Or.inl rfl)⟩)
  rintro t ((rfl|he)|⟨z,hz,rfl⟩)
  · exact (min_le_left _ _).trans h.1
  · exact (min_le_right _ _).trans_eq (mem_singleton_iff.mp he).symm
  · exact (min_le_left _ _).trans (h.2 z hz)

/-- Lemma 2.59 (nri:s2:noreturn), positivity, continuity and definability
of the prescribed radius on the full open base O. -/
theorem radius_positive : Positive C.S (base C) (radius C) := by
  obtain ⟨_,hO,ho,hD,hzero⟩ := domain C
  let p := fun b : Point C.m ↦ concatenate b (0 : Point C.k)
  let c := cappedDistance (disk C) ∘ p
  let r := fun b ↦ ‖C.P b‖ / (1 + ‖C.N b‖)
  have hc : Continuous (cappedDistance (disk C)) := by
    apply LipschitzWith.continuous (K := 1)
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    simpa only [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul,Real.norm_eq_abs] using
      cap_lipschitz (disk C) x y
  have hp : Continuous p :=
    (unpack _ _).symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hpd : C.S.DefMap (base C) p := by
    apply RankAux.position_def (h := fun _ ↦ (0 : Point C.k)) _ (fun _ ↦ rfl)
    apply map_of_test
    rcases Nat.eq_zero_or_pos C.m with hm | hm
    · have hs : Subsingleton (Point C.m) := by rw [hm]; infer_instance
      rcases (base C).eq_empty_or_nonempty with he | he
      · exact iff_test (Test.true_test C.S _).neg (fun _ ↦ by simp [he])
      · rw [he.eq_univ]
        exact (Test.true_test C.S _).conj ((second _ _).eq (fun _ ↦ Formula.const 0) C.S)
    exact ((first _ _).mem (Nat.add_pos_left hm _) hm hO).conj
      ((second _ _).eq (fun _ ↦ Formula.const 0) C.S)
  have hcd : C.S.DefScalar (base C) c :=
    RankAux.compose_def (dim C.m C.k).pos hpd (cap_def hD) (mapsTo_univ _ _)
  have hr : C.S.DefScalar C.U r := by
    apply combine (length_def (dim C.m C.k).pos (position C).2)
      (op_def (dim C.m C.k).pos C.k.pos C.frame.2) (fun a b t ↦ t * (1+b) = a)
      (fun a b t ↦ (t.mul ((Formula.const 1).add b)).eq a C.S)
    intro x _ t
    exact (eq_div_iff (by positivity : 1 + ‖C.N x‖ ≠ 0)).symm
  have hm := min_def hcd (restrict one_pos hr hO inter_subset_left)
  have he : radius C = fun b ↦ min (c b) (r b) / 2 := funext (radius_eq C)
  rw [he]
  refine ⟨?_,?_,?_⟩
  · apply combine hm hm (fun a _ t ↦ t * 2 = a)
      (fun a _ t ↦ (t.mul (Formula.const 2)).eq a C.S)
    exact fun x _ t ↦ (eq_div_iff two_ne_zero).symm
  · have hrc : ContinuousOn r C.U := (position C).1.continuousOn.norm.div
      (continuousOn_const.add C.frame.1.continuousOn.norm) (fun _ _ ↦ by positivity)
    exact (((hc.comp hp).continuousOn).inf (hrc.mono inter_subset_left)).div_const _
  · intro b hb
    have hpc : 0 < c b := (Set.ext_iff.mp (cap_domain ho) _).mp (hzero b hb)
    have hpr : 0 < r b := div_pos (norm_pos_iff.mpr hb.2.2) (by positivity)
    exact half_pos (lt_min hpc hpr)

/-- Lemma 2.59 (nri:s2:noreturn), both inequalities on the closed ball. -/
theorem radius_ball (b) (hb : b ∈ base C) (y : Point C.k) (hy : ‖y‖ ≤ radius C b) :
    concatenate b y ∈ disk C ∧ ‖chartMap C (concatenate b y) - C.P b‖ ≤ ‖C.P b‖ / 2 := by
  have hr := (radius_positive C).2.2 b hb
  rw [radius_eq] at hy hr
  have hD : concatenate b y ∈ disk C := by
    by_contra hn
    have h := ((le_cap (disk C) (concatenate b (0 : Point C.k)) _).mp le_rfl).2 _ hn
    rw [Fourth.cat_sub,sub_self,zero_sub] at h
    have hq : ‖concatenate (0 : Point C.m) (-y)‖ = ‖y‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),Fourth.norm_cat,norm_zero,norm_neg]
      ring
    rw [hq] at h
    linarith [min_le_left (cappedDistance (disk C) (concatenate b (0 : Point C.k)))
      (‖C.P b‖ / (1 + ‖C.N b‖))]
  refine ⟨hD,?_⟩
  have he := C.expression _ hD.1.1
  change C.Φ (unpack _ _ (concatenate b y)) = _ at he
  simp only [unpack_cat] at he
  simp only [chartMap,Function.comp_apply,unpack_cat,he,add_sub_cancel_left]
  refine (chart_action_bound _ _).trans ?_
  have h : ‖y‖ * 2 ≤ ‖C.P b‖ / (1 + ‖C.N b‖) :=
    ((le_div_iff₀ two_pos).mp hy).trans (min_le_right _ _)
  have h' := (le_div_iff₀ (by positivity : 0 < 1 + ‖C.N b‖)).mp h
  linarith [norm_nonneg y]

#print axioms radius
#print axioms radius_eq
#print axioms radius_positive
#print axioms radius_ball

end DefinableGradient.Barrier.NoReturn
