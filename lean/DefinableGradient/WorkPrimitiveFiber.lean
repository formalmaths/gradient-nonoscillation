module

public import DefinableGradient.WorkPrimitiveComponents
public import DefinableGradient.FiberCoordinatesDeriv
public import DefinableGradient.LevelChoiceCoordinates

/-! # The locus of nonzero vertical derivative -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkPrimitive
open Matrix OMinimal Formula Minimum NormalChart

variable {S : OMinimal} {m : ℕ} {V : Set (Point m)} {M : ℝ}
  {f D : Point m × ℝ → ℝ}

open Choice Cover

/-- Lemma 3.29 (lem:work-primitive), represent f in concatenated
coordinates on its open domain. -/
theorem packed_density (hf : Density S V M f) :
    S.DefScalar (readPair ⁻¹' (V ×ˢ Ioo 0 1)) (f ∘ readPair) ∧
    ContDiffOn ℝ 1 (f ∘ readPair) (readPair ⁻¹' (V ×ˢ Ioo 0 1)) ∧
    ContDiff ℝ 1 (readPair (m := m)) := by
  have hc : ContDiff ℝ 1 (readPair (m := m)) := by
    have hl : ContDiff ℝ 1 (last m 1) := (unpack m 1).contDiff.snd
    exact (unpack m 1).contDiff.fst.prodMk (contDiff_euclidean.mp hl 0)
  refine ⟨?_,hf.1.comp hc.contDiffOn (fun _ h ↦ h),hc⟩
  unfold DefScalar DefMap
  convert hf.2.2 using 1
  apply iff_of_eq
  apply congrArg S.DefSet
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨readPair x,hx,by simp only [Function.comp_apply,pair_read]⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨Cap.pair x,by simpa only [mem_preimage,read_pair] using hx,
      by simp only [Function.comp_apply,read_pair]⟩

/-- Lemma 3.29 (lem:work-primitive, eq:kernel-variation), the
definable locus where the vertical derivative does not vanish. -/
theorem moving_family (ho : IsOpen V) (hf : Density S V M f) :
    ScalarFamily S (fun y ↦ {v | (y,v) ∈ V ×ˢ Ioo 0 1 ∧
      deriv (fun t ↦ f (y,t)) v ≠ 0}) := by
  let Q := readPair ⁻¹' (V ×ˢ Ioo 0 1)
  let e := concatenate (0 : Point m) (singletonCoord 1)
  let g := f ∘ readPair (m := m)
  obtain ⟨hd,hc,hp⟩ := packed_density hf
  have hQ : IsOpen Q := (ho.prod isOpen_Ioo).preimage hp.continuous
  have he := Unary.direction_def hQ hd hc e
  have h : Test S (fun x : Point (m + 1) ↦
      ∃ r : ℝ, (x ∈ Q ∧ r = fderiv ℝ g x e) ∧ r ≠ 0) := by
    apply exists_real (Nat.succ_pos _)
    exact (scalar he (Nat.succ_pos _) (Nat.succ_pos _) (first _ _) (second _ _ 0)).conj
      (((second _ _ 0).eq (Formula.const 0) S).neg)
  apply iff_test h
  intro x
  have hx : readPair x = (fstCoord m 1 x,x (Fin.last m)) := rfl
  have heq (hq : x ∈ Q) : fderiv ℝ g x e =
      deriv (fun t ↦ f (fstCoord m 1 x,t)) (x (Fin.last m)) := by
    have hu : concatenate (fstCoord m 1 x) (singletonCoord (x (Fin.last m))) = x :=
      pair_read x
    have hdiff : DifferentiableAt ℝ g
        (concatenate (fstCoord m 1 x) (singletonCoord (x (Fin.last m)))) := by
      rw [hu]
      exact (hc.contDiffAt (hQ.mem_nhds hq)).differentiableAt one_ne_zero
    have ht := Unary.vertical_direction hdiff
    rw [hu] at ht
    have hh (t) : g (concatenate (fstCoord m 1 x) (singletonCoord t)) =
        f (fstCoord m 1 x,t) := congrArg f (read_pair (fstCoord m 1 x,t))
    simpa only [hh] using ht
  simp only [Q, mem_preimage,hx,mem_ofPred_eq]
  constructor
  · rintro ⟨_,⟨hq,rfl⟩,hr⟩
    exact ⟨hq,by rw [← heq hq]; exact hr⟩
  · exact fun h ↦ ⟨_,⟨h.1,rfl⟩,by rw [heq h.1]; exact h.2⟩

#print axioms packed_density
#print axioms moving_family

end DefinableGradient.Levels.WorkPrimitive
