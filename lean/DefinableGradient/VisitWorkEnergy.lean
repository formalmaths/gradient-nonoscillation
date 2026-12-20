module

public import DefinableGradient.VisitWorkMetric
public import DefinableGradient.Levels

/-! # The restricted energy and its graph -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.DiskWork
open Matrix OMinimal Formula Minimum Time NormalChart

variable (C : DiskVisits) {p : ℕ+} {O U E : Set (Point C.m)}
  {φ : Point C.m → Point p}

/-- Lemma 3.41 (lem:s3-work), the restricted energy domain 𝔒. -/
def domain (U : Set (Point C.m)) := C.𝓞 ∩ (U ×ˢ C.D)

/-- Lemma 3.41 (lem:s3-work). The bounded definable physical energy
pulled back to the open admissible disk over the common base. -/
theorem energy (hU : U ∈ C.family) (ho : IsOpen U) :
    IsOpen (domain C U) ∧ C.S.DefSet (joint '' domain C U) ∧
      ContDiffOn ℝ 1 C.H (domain C U) ∧ Bornology.IsBounded (C.H '' domain C U) ∧
      C.S.DefSet ((fun w ↦ concatenate (joint w) (singletonCoord (C.H w))) '' domain C U) := by
  have hm : MapsTo C.Λ (domain C U) C.Ω := by
    intro w hw
    exact (show w ∈ (C.W ×ˢ C.D) ∩ C.Λ ⁻¹' C.Ω from C.admissible ▸ hw.1).2
  have hs : domain C U ⊆ C.W ×ˢ C.D := by
    rw [domain,C.admissible]
    exact inter_subset_left.trans inter_subset_left
  have hreg := ((regular C).mono hs).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hd : C.S.DefSet
      ((fun w ↦ concatenate (joint w) (singletonCoord (C.H w))) '' domain C U) := by
    let d := C.m + C.k.val
    let y := fun x ↦ fstCoord C.m C.k.val (fstCoord d 1 x)
    let z := fun x ↦ last C.m C.k.val (fstCoord d 1 x)
    have hy : Tuple y := fun i ↦ first d 1 (i.castAdd C.k.val)
    have hz : Tuple z := fun i ↦ first d 1 (i.natAdd C.m)
    have ht : Test C.S (fun t : Point (d + 1) ↦ ∃ x : Point (dim C.m C.k),
        ((y t,z t) ∈ C.W ×ˢ C.D ∧ x = C.Λ (y t,z t)) ∧
        (x ∈ C.Ω ∧ last d 1 t = singletonCoord (C.F x))) := by
      apply exists_point (Nat.succ_pos _) (dim C.m C.k).pos
      have hn := Nat.add_pos_left (Nat.succ_pos d) (dim C.m C.k).val
      exact (Toll.physical_test C hn (hy.lift _) (hz.lift _) (second _ _)).conj
        (graph C.flow.definableF hn (dim C.m C.k).pos (second _ _) ((second d 1).lift _))
    apply iff_test ((hy.mem (Nat.succ_pos _) C.positiveDim hU.2.1).conj ht)
    intro t
    constructor
    · rintro ⟨hu,_,⟨hw,rfl⟩,hx,hh⟩
      have h : (y t,z t) ∈ C.𝓞 := by rw [C.admissible]; exact ⟨hw,hx⟩
      refine ⟨(y t,z t),⟨h,hu,hw.2⟩,?_⟩
      dsimp only [joint]
      rw [C.energy h,Function.comp_apply,← hh]
      unfold y z
      rw [split_coords,split_coords]
    · rintro ⟨⟨v,w⟩,hw,rfl⟩
      have h := hw.1
      rw [C.admissible] at h
      simp only [y,z,joint,fstCoord_concat,last_concat]
      exact ⟨hw.2.1,_,⟨h.1,rfl⟩,h.2,congrArg singletonCoord (C.energy hw.1)⟩
  refine ⟨(ProfileJet.open_admissible C.toAnchored).inter
    (ho.prod (by rw [C.disk]; exact Metric.isOpen_ball)),?_,
    (C.flow.regular.comp hreg hm).congr (fun _ hw ↦ C.energy hw.1),?_,hd⟩
  · have h := C.S.project (n := C.m + C.k.val) (m := 1) hd
    simpa only [image_image,fstCoord_concat] using h
  · apply C.flow.bounded.subset
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨C.Λ w,hm hw,(C.energy hw.1).symm⟩

#print axioms domain
#print axioms energy

end DefinableGradient.Visits.DiskWork
