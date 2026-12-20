module

public import DefinableGradient.PolarItineraryOriginal
public import DefinableGradient.PolarField
public import DefinableGradient.Lift
public import DefinableGradient.DiskMetricConcat

/-! # Access and the observation list on the small cylinder -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Annulus
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) {q : ℕ+} {j : Point (C.m + 1) → Point q}
    {D G : Set ℝ} {O E Z : Set (Point (C.m + 1))}
    {A W : Set (Point C.m)} {a : Point C.m → ℝ}

/-- Lemma 4.9 (lem:annulus-transfer, eq:annulus-input). The observation
before the final normalized height is appended. -/
def input (j : Point (C.m + 1) → Point q) (y : Point (C.m + 1)) : Point (length C q) :=
  concatenate (concatenate (concatenate y (flatten (frame C (base y))))
    (‖y‖ ^ ((C.β : ℝ) - 1) • y)) (j y)

/-- Lemma 4.9 (lem:annulus-transfer), first argument. Apply part (vi)
of 4.8 to the polar quantities of Setting 4.6. -/
theorem access : C.accessed ≠ ∅ ∧ 1 ≤ C.m := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ha⟩ :=
    Polar.order_original C (Polar.canonicalField C)
  exact ha

/-- Lemma 4.9 (lem:annulus-transfer, eq:annulus-input). The small
cylinder bounds the position by two. -/
theorem bounded : Bornology.IsBounded (Polar.smallDomain C) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨2,?_⟩
  intro y hy
  let b := fstCoord C.m 1 y
  have hP := C.position.1 hy.1.1
  rw [Metric.mem_ball,dist_zero_right] at hP
  have hb : ‖b‖ ≤ 1 := by
    refine le_trans ?_ (hP.le.trans C.flow.hε.2)
    rw [C.position.2 _ hy.1.1]
    exact Fourth.norm_first _ _
  have hs : ‖singletonCoord (y (Fin.last C.m))‖ ≤ 1 := by
    change ‖Barrier.scalarIsometry (y (Fin.last C.m))‖ ≤ 1
    rw [Barrier.scalarIsometry.norm_map,Real.norm_of_nonneg (show 0 ≤ y _ from hy.1.2.le)]
    exact hy.2.le
  have he : concatenate b (singletonCoord (y (Fin.last C.m))) = y :=
    (splitHomeo C.m).apply_symm_apply y
  exact (congrArg norm he.symm).trans_le ((DiskMetric.cat_bound _ _).trans (by linarith))

section
variable {m a b : ℕ} {E : Set (Point m)} {S : OMinimal} {f : Point m → Point a}
    {g : Point m → Point b}

/-- Lemma 4.9 (lem:annulus-transfer, eq:annulus-input). Concatenate
the C¹ observation blocks without changing their order. -/
theorem append (hm : 0 < m)
    (hf : Bornology.IsBounded (f '' E) ∧ S.DefMap E f ∧ ContDiffOn ℝ 1 f E)
    (hg : Bornology.IsBounded (g '' E) ∧ S.DefMap E g ∧ ContDiffOn ℝ 1 g E) :
    let j := fun y ↦ concatenate (f y) (g y)
    Bornology.IsBounded (j '' E) ∧ S.DefMap E j ∧ ContDiffOn ℝ 1 j E := by
  refine ⟨?_,?_,(unpack a b).symm.contDiff.comp_contDiffOn (hf.2.2.prodMk hg.2.2)⟩
  · obtain ⟨A,hA⟩ := hf.1.exists_norm_le
    obtain ⟨B,hB⟩ := hg.1.exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (A^2 + B^2),?_⟩
    rintro _ ⟨y,hy,rfl⟩
    rw [Real.le_sqrt (norm_nonneg _) (by positivity),Fourth.norm_cat]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hA _ (mem_image_of_mem f hy)) _)
      (pow_le_pow_left₀ (norm_nonneg _) (hB _ (mem_image_of_mem g hy)) _)
  · apply map_of_test
    have hn := Nat.add_pos_left hm (a+b)
    have hu : Tuple (fun x ↦ fstCoord a b (Formula.last m (a+b) x)) :=
      fun i ↦ second m (a+b) (i.castAdd b)
    have hv : Tuple (fun x ↦ Formula.last a b (Formula.last m (a+b) x)) :=
      fun i ↦ second m (a+b) (i.natAdd a)
    apply iff_test ((graph hf.2.1 hn hm (first _ _) hu).conj
      (graph hg.2.1 hn hm (first _ _) hv))
    intro x
    constructor
    · rintro ⟨⟨hx,hu'⟩,_,hv'⟩
      exact ⟨hx,(split_coords (n := a) (m := b) _).symm.trans (by rw [hu',hv'])⟩
    · rintro ⟨hx,he⟩
      rw [he,fstCoord_concat,last_concat]
      exact ⟨⟨hx,rfl⟩,hx,rfl⟩


end

#print axioms input
#print axioms access
#print axioms bounded
#print axioms append

end DefinableGradient.Lift.Annulus
