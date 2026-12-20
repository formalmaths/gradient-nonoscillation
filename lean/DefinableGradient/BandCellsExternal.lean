module

public import DefinableGradient.BandCellsEnergyStack

/-! # The external parameter and its original coordinate order -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart Cover

open ScalarCounts Blocks
variable {S : OMinimal} {p m k n : ℕ+} {L : Set (Point p × Point m × ℝ)}
  {f : Point p × Point m × ℝ → Point n} {b : Point p × Point m × ℝ → Point k}
  {T : Set (Point p)} {U : Set (Point m)} {V : Set (Point (p.val + m.val))}

/-- Lemma 3.24 (lem:band-cells). The joint parameter base in the
coordinate order of the projected partition. -/
theorem base_def (ht : S.DefSet T) (hu : S.DefSet U) :
    S.DefSet (joint '' (T ×ˢ U)) := by
  have hd := Nat.add_pos_left p.pos m.val
  apply iff_test (((first _ _).mem hd p.pos ht).conj ((second _ _).mem hd m.pos hu))
  intro z
  constructor
  · exact fun h ↦ ⟨_,show (fstCoord p m z,last p m z) ∈ T ×ˢ U from h,split_coords z⟩
  · rintro ⟨⟨t,y⟩,hy,rfl⟩
    simp only [joint,fstCoord_concat,last_concat]
    exact hy

/-- Lemma 3.24 (lem:band-cells). Recover the original parameter and
base vector from membership in the projected domain. -/
theorem in_base {x} (hx : x ∈ joint '' (T ×ˢ U)) :
    fstCoord p m x ∈ T ∧ last p m x ∈ U := by
  obtain ⟨⟨t,y⟩,hy,rfl⟩ := hx
  simp only [joint,fstCoord_concat,last_concat]
  exact hy

/-- Lemma 3.24 (lem:band-cells). Definability in concatenated coordinates. -/
theorem map_external (hf : S.DefSet ((fun z ↦ concatenate (external z) (f z)) '' L)) :
    S.DefMap (external '' L) (f ∘ unpackExt) := by
  unfold DefMap
  rw [image_image]
  simpa only [Function.comp_apply,read_ext] using hf

/-- Lemma 3.24 (lem:band-cells). The tuple (t,y,E) is the appended
height above x=(t,y), without permuting the variables. -/
theorem ext_height (x : Point (p.val + m.val)) (v : ℝ) :
    external (fstCoord p m x,last p m x,v) = concatenate x (singletonCoord v) := by
  change concatenate _ (concatenate _ _) = _
  rw [← regroup_last,split_coords]

/-- Lemma 3.24 (lem:band-cells). The vertical fiber in original coordinates. -/
theorem ext_fiber (L : Set (Point p × Point m × ℝ)) (x : Point (p.val + m.val)) :
    {v | concatenate x (singletonCoord v) ∈ external '' L} =
      {v | (fstCoord p m x,last p m x,v) ∈ L} := by
  ext v
  simp only [mem_ofPred_eq,← ext_height (p := p) (m := m) x v]
  constructor
  · rintro ⟨z,hz,he⟩
    have h := congrArg unpackExt he
    rw [read_ext,read_ext] at h
    exact h ▸ hz
  · exact mem_image_of_mem _

/-- Lemma 3.24 (lem:band-cells). Smoothness of f on an included cell
in the unflattened variables used for the chain rule. -/
theorem smooth_external {B : Set (Point (p.val + (m.val + 1)))}
    (hc : ContDiffOn ℝ 2 (f ∘ unpackExt) B) : ContDiffOn ℝ 2 f (external ⁻¹' B) := by
  have h : ContDiff ℝ 2 (fun t : ℝ ↦ singletonCoord t) :=
    contDiff_euclidean.mpr fun _ ↦ contDiff_id
  have hp : ContDiff ℝ 2 (Cap.pair (n := m.val)) :=
    (unpack m 1).symm.contDiff.comp (contDiff_fst.prodMk (h.comp contDiff_snd))
  have he : ContDiff ℝ 2 (external (p := p.val) (m := m.val)) :=
    (unpack p (m.val+1)).symm.contDiff.comp (contDiff_fst.prodMk (hp.comp contDiff_snd))
  exact (hc.comp he.contDiffOn (fun _ hx ↦ hx)).congr
    fun z _ ↦ (congrArg f (read_ext z)).symm

#print axioms base_def
#print axioms in_base
#print axioms map_external
#print axioms ext_height
#print axioms ext_fiber
#print axioms smooth_external

end DefinableGradient.Levels.BandCells
