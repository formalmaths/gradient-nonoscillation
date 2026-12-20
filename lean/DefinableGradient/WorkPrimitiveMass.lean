module

public import DefinableGradient.WorkPrimitiveLimit
public import DefinableGradient.RankJacobian

/-! # Definable superlevel sets and their mass -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkPrimitive
open Matrix OMinimal Formula Minimum NormalChart

variable {S : OMinimal} {m : ℕ} {V : Set (Point m)} {M : ℝ}
  {f D : Point m × ℝ → ℝ}

open Choice Cover

/-- Lemma 3.29 (lem:work-primitive, eq:kernel-mass). The superlevel
sets on the prescribed subinterval form a definable scalar family.
Use empty fibers off W. -/
theorem superlevels {W : Set (Point m)} (hm : 0 < m) (hf : Density S V M f)
    (hw : S.DefSet W) (hsu : W ⊆ V) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1) (θ : ℝ) :
    ScalarFamily S (fun y ↦ {v ∈ Ioo s t | y ∈ W ∧ θ < f (y,v)}) := by
  let x := fstCoord m 1
  let v := fun p : Point (m + 1) ↦ p (Fin.last m)
  have h : Test S (fun p ↦ v p ∈ Ioo s t ∧ x p ∈ W ∧ ∃ r,
      (Cap.pair (x p,v p) ∈ readPair ⁻¹' (V ×ˢ Ioo 0 1) ∧
        r = (f ∘ readPair) (Cap.pair (x p,v p))) ∧ θ < r) := by
    refine ((coord (Fin.last m)).inSet S (convex_Ioo _ _)).conj
      (((first m 1).mem (Nat.succ_pos _) hm hw).conj ?_)
    apply exists_real (Nat.succ_pos _)
    exact (scalar (packed_density hf).1 (Nat.succ_pos _) (Nat.succ_pos _)
      (((first m 1).cat (coord (Fin.last m)).single).lift 1) (second (m + 1) 1 0)).conj
      ((Formula.const θ).lt (second _ _ 0) S)
  apply iff_test h
  intro p
  simp only [mem_preimage,Function.comp_apply,read_pair]
  constructor
  · rintro ⟨hv,hy,_,⟨_,rfl⟩,hh⟩
    exact ⟨hv,hy,hh⟩
  · exact fun h ↦ ⟨h.1,h.2.1,_,⟨⟨hsu h.2.1,Ioo_subset_Ioo hs ht h.1⟩,rfl⟩,h.2.2⟩

/-- Lemma 3.29 (lem:work-primitive, eq:kernel-mass). Integrate
f ≤ θ + M 1_A. The integral of the indicator is written as the
integral of the constant one over A. -/
theorem mass_upper (hf : Density S V M f)
    (hD : ∀ y ∈ V, ∀ t ∈ Icc 0 1, D (y, t) = primitive f y t)
    {y} (hy : y ∈ V) {s t θ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hst : s < t) (hp : 0 < θ) (hM : 1 ≤ M) :
    let A := {v ∈ Ioo s t | θ < f (y,v)}
    IsOpen A ∧ D (y,t) - D (y,s) ≤ θ + M * ∫ _v in A, (1 : ℝ) := by
  intro A
  let g := fun v ↦ f (y,v)
  have hc : ContinuousOn g (Ioo s t) :=
    hf.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ h ↦ ⟨hy,Ioo_subset_Ioo hs.1 ht.2 h⟩)
  have ha : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro v hv
    have hh := hc.continuousAt (isOpen_Ioo.mem_nhds hv.1)
    exact inter_mem (isOpen_Ioo.mem_nhds hv.1) (hh (Ioi_mem_nhds hv.2))
  refine ⟨ha,?_⟩
  have hg : IntervalIntegrable g volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).mpr
      ((integrable hf hy).mono_set (Ioo_subset_Ioo hs.1 ht.2))
  have hg' : IntervalIntegrable g volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1).mpr
      ((integrable hf hy).mono_set (Ioo_subset_Ioo le_rfl hs.2))
  have he : D (y,t) - D (y,s) = ∫ v in s..t, g v := by
    rw [hD y hy _ ht,hD y hy _ hs,sub_eq_iff_eq_add,add_comm]
    exact (intervalIntegral.integral_add_adjacent_intervals hg' hg).symm
  let H := A.indicator (fun _ ↦ (1 : ℝ))
  have hi : IntervalIntegrable H volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le]
    have hh : IntegrableOn (fun _ ↦ (1 : ℝ)) (Ioo s t) volume := integrableOn_const (by simp)
    exact hh.indicator ha.measurableSet
  have hθ : IntervalIntegrable (fun _ ↦ θ) volume s t := intervalIntegrable_const
  have hu := intervalIntegral.integral_mono_on_of_le_Ioo hst.le hg (hθ.add (hi.const_mul M))
  have hle (v) (hv : v ∈ Ioo s t) : g v ≤ θ + M * H v := by
    by_cases h : θ < f (y,v)
    · have hval := hf.2.1 (show (y,v) ∈ V ×ˢ Ioo 0 1 from ⟨hy,Ioo_subset_Ioo hs.1 ht.2 hv⟩)
      rw [show H v = 1 from indicator_of_mem (show v ∈ A from ⟨hv,h⟩) _,mul_one]
      exact hval.2.trans (le_add_of_nonneg_left hp.le)
    · exact (le_of_not_gt h).trans (le_add_of_nonneg_right
        (mul_nonneg (zero_le_one.trans hM) (indicator_nonneg (fun _ _ ↦ zero_le_one) v)))
  rw [he]
  refine (hu hle).trans ?_
  rw [intervalIntegral.integral_add hθ (hi.const_mul M),intervalIntegral.integral_const,
    smul_eq_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hst.le,
    integral_Ioc_eq_integral_Ioo]
  unfold H
  rw [integral_indicator ha.measurableSet,
    Measure.restrict_restrict ha.measurableSet,
    inter_eq_self_of_subset_left (show A ⊆ Ioo s t from fun _ h ↦ h.1)]
  exact add_le_add_left (mul_le_of_le_one_left hp.le
    (show t - s ≤ 1 by linarith [hs.1,ht.2])) _

#print axioms superlevels
#print axioms mass_upper

end DefinableGradient.Levels.WorkPrimitive
