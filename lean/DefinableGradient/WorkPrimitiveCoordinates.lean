module

public import DefinableGradient.WorkPrimitiveWeight

/-! # The scalar interval and derivative norm in Lemma 3.10 -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkPrimitive
open Matrix OMinimal Formula Minimum NormalChart

variable {S : OMinimal} {m : ℕ} {V : Set (Point m)} {M : ℝ}
  {f D : Point m × ℝ → ℝ}

open Barrier Choice

/-- Lemma 3.29 (lem:work-primitive, eq:kernel-payment), lift the open
energy interval to ℝ¹ in Lemma 3.10, retaining its full open domain. -/
theorem interval_data (ho : IsOpen V) (hf : Density S V M f) :
    let Z := {z : Point 1 | z 0 ∈ Ioo (0 : ℝ) 1}
    let F := fun p : Point m × Point 1 ↦ singletonCoord (f (p.1,p.2 0))
    Z.Nonempty ∧ Bornology.IsBounded Z ∧ S.DefSet Z ∧ IsOpen (V ×ˢ Z) ∧
    S.DefSet ((fun x ↦ concatenate x.1 x.2) '' (V ×ˢ Z)) ∧
    ContDiffOn ℝ 1 F (V ×ˢ Z) ∧ DefPairMap S (V ×ˢ Z) F ∧
    Bornology.IsBounded (F '' (V ×ˢ Z)) := by
  intro Z F
  obtain ⟨hd,_,_⟩ := packed_density hf
  let Q := readPair ⁻¹' (V ×ˢ Ioo 0 1)
  have he (z : Point 1) : singletonCoord (z 0) = z := by
    ext i
    exact congrArg (fun j ↦ z j) (Subsingleton.elim 0 i)
  have hcat : (fun x ↦ concatenate x.1 x.2) '' (V ×ˢ Z) = Q := by
    ext x
    constructor
    · rintro ⟨⟨y,z⟩,h,rfl⟩
      simp only [Q,mem_preimage,readPair,fstCoord_concat,last_concat]
      exact h
    · intro h
      exact ⟨(fstCoord _ _ x,last _ _ x),h,split_coords x⟩
  have hP : ContDiff ℝ 1 (fun p : Point m × Point 1 ↦ (p.1,p.2 0)) :=
    contDiff_fst.prodMk (contDiff_euclidean.mp contDiff_snd 0)
  have hF : DefPairMap S (V ×ˢ Z) F := by
    unfold DefPairMap
    convert hf.2.2 using 1
    apply iff_of_eq
    apply congrArg S.DefSet
    ext x
    constructor
    · rintro ⟨⟨y,z⟩,h,rfl⟩
      exact ⟨(y,z 0),h,by simp only [Cap.pair,he,F,Function.comp_apply]⟩
    · rintro ⟨⟨y,t⟩,h,rfl⟩
      exact ⟨(y,singletonCoord t),h,rfl⟩
  refine ⟨⟨singletonCoord (1/2),by change (1/2 : ℝ) ∈ Ioo 0 1; norm_num⟩,?_,
    (coord 0).inSet S (convex_Ioo _ _),ho.prod ?_,hcat ▸ S.domain hd,?_,hF,?_⟩
  · refine isBounded_iff_forall_norm_le.mpr ⟨1,fun z hz ↦ ?_⟩
    have hn : ‖scalarIsometry (z 0)‖ = ‖z 0‖ := scalarIsometry.norm_map _
    rw [show scalarIsometry (z 0) = z from he z] at hn
    rw [hn,Real.norm_of_nonneg hz.1.le]
    exact hz.2.le
  · exact isOpen_Ioo.preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).continuous
  · exact scalarIsometry.toContinuousLinearMap.contDiff.comp_contDiffOn
      (hf.1.comp hP.contDiffOn (fun _ h ↦ h))
  · refine isBounded_iff_forall_norm_le.mpr ⟨M,?_⟩
    rintro _ ⟨⟨y,z⟩,h,rfl⟩
    have ht := hf.2.1 (show (y,z 0) ∈ V ×ˢ Ioo 0 1 from h)
    change ‖scalarIsometry (f (y,z 0))‖ ≤ M
    rw [scalarIsometry.norm_map,Real.norm_of_nonneg ht.1.le]
    exact ht.2

/-- Lemma 3.29 (lem:work-primitive, eq:kernel-payment), in ℝ¹ the
vertical operator norm is bounded by the absolute scalar derivative. -/
theorem vertical_bound {g : ℝ → ℝ} {z : Point 1} (hd : DifferentiableAt ℝ g (z 0)) :
    ‖fderiv ℝ (fun v : Point 1 ↦ singletonCoord (g (v 0))) z‖ ≤ |deriv g (z 0)| := by
  let P : Point 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  have h := hd.hasDerivAt.comp_hasFDerivAt z (P.hasFDerivAt (x := z))
  have he := (scalarIsometry.toContinuousLinearMap.hasFDerivAt.comp z h).fderiv
  apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
  intro v
  rw [show fderiv ℝ (fun w : Point 1 ↦ singletonCoord (g (w 0))) z = _ from he]
  change ‖scalarIsometry (deriv g (z 0) • v 0)‖ ≤ _
  rw [scalarIsometry.norm_map,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v 0) (abs_nonneg _)

#print axioms interval_data
#print axioms vertical_bound

end DefinableGradient.Levels.WorkPrimitive
