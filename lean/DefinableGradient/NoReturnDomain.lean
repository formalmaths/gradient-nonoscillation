module

public import DefinableGradient.AmbientMetric
public import DefinableGradient.Barrier
public import DefinableGradient.RankBounds
public import DefinableGradient.InverseCoordinates
public import DefinableGradient.InverseGraph
public import DefinableGradient.ScalarVelocity

/-! # The chart and potential domains in the no-return lemma -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Barrier.NoReturn
open NormalChart OMinimal Formula Minimum
variable (C : Normal)

abbrev chartTube := unpack C.m C.k.val ⁻¹' C.T
abbrev chartMap := C.Φ ∘ unpack C.m C.k.val
def base := C.U ∩ C.P ⁻¹' (C.Ω \ {0})
def disk := chartTube C ∩ (fstCoord C.m C.k.val ⁻¹' base C) ∩ chartMap C ⁻¹' C.Ω
def potential (z : Point (dim C.m C.k)) :=
  C.F (chartMap C z) - C.F (C.P (fstCoord C.m C.k.val z))

/-- Lemma 2.59 (nri:s2:noreturn), the graph position on U. -/
theorem position : ContDiffOn ℝ 2 C.P C.U ∧ C.S.DefMap C.U C.P := by
  let P := fun b ↦ concatenate b (C.h b)
  have he (b) (hb : b ∈ C.U) : C.P b = P b := C.position.2 b hb
  have hc : ContDiffOn ℝ 2 P C.U :=
    (unpack C.m C.k.val).symm.contDiff.comp_contDiffOn (contDiffOn_id.prodMk C.graph.1)
  have hd := RankAux.position_def (P := P) C.graph.2.1 (fun _ ↦ rfl)
  exact ⟨hc.congr he,by
    unfold OMinimal.DefMap at hd ⊢
    rwa [Set.image_congr (fun b hb ↦ congrArg (concatenate b) (he b hb))]⟩

/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:disk-domain), the tube and the affine frame map
in the joint Euclidean coordinates, retaining the zero-dimensional base. -/
theorem chart : C.S.DefSet (chartTube C) ∧ C.S.DefMap (chartTube C) (chartMap C) := by
  let d := (dim C.m C.k).val
  let j := d * C.k.val
  have hd : 0 < d := Nat.add_pos_right _ C.k.pos
  have hj := Nat.mul_pos hd C.k.pos
  have hT : C.S.DefSet (chartTube C) := by
    convert C.tube.2.2.1 using 1
    ext z
    exact ⟨fun h ↦ ⟨unpack _ _ z,h,(unpack _ _).symm_apply_apply _⟩,by
      rintro ⟨p,hp,rfl⟩
      simpa only [chartTube,mem_preimage,unpack_cat] using hp⟩
  refine ⟨hT,?_⟩
  let x := fstCoord d d
  let b : Point (d + d) → Point C.m := fun t ↦ fstCoord C.m C.k.val (x t)
  let y : Point (d + d) → Point C.k := fun t ↦ last C.m C.k.val (x t)
  have hb : Tuple b := fun i ↦ first d d (i.castAdd C.k.val)
  have hy : Tuple y := fun i ↦ first d d (i.natAdd C.m)
  have htest : Test C.S (fun t : Point (d + d) ↦ ∃ p : Point d, (b t ∈ C.U ∧ p = C.P (b t)) ∧
      ∃ w : Point j, (b t ∈ C.U ∧ w = flatten (C.N (b t))) ∧
      p = last d d t - Matrix.toEuclideanLin (unflat d C.k.val w) (y t)) := by
    apply exists_point (Nat.add_pos_left hd _) hd
    have h₁ := Nat.add_pos_left (Nat.add_pos_left hd d) d
    apply (InverseGraph.map_test h₁ hd (position C).2 (hb.lift d) (second _ d)).conj
    apply exists_point h₁ hj
    have h₂ := Nat.add_pos_left h₁ j
    exact (InverseGraph.map_test h₂ hj C.frame.2 ((hb.lift d).lift j) (second _ j)).conj
      (((second _ d).lift j).eq ((((second d d).lift d).lift j).sub
        (action_terms (a := d) (b := C.k.val) (second _ j) ((hy.lift d).lift j))) C.S)
  apply map_of_test
  apply iff_test (((first d d).mem (Nat.add_pos_left hd _) hd hT).conj htest)
  intro t
  apply and_congr_right
  intro hx
  have hbase := (C.tube.1 hx).1
  have he := C.expression _ hx
  have hdecode : unflat d C.k.val (flatten (C.N (b t))) = C.N (b t) := unflat_flatten _
  constructor
  · rintro ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,h⟩
    have hrep := congrArg (fun M : Matrix (Fin d) (Fin C.k) ℝ ↦
      (C.P (b t) : Point d) + Matrix.toEuclideanLin M (y t)) hdecode
    exact (eq_sub_iff_add_eq.mp h).symm.trans (hrep.trans he.symm)
  · intro h
    exact ⟨_,⟨hbase,rfl⟩,_,⟨hbase,rfl⟩,by
      apply eq_sub_iff_add_eq.mpr
      exact (congrArg (fun M : Matrix (Fin d) (Fin C.k) ℝ ↦
        (C.P (b t) : Point d) + Matrix.toEuclideanLin M (y t)) hdecode).trans
          (he.symm.trans h.symm)⟩

/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:disk-domain), pull a definable set back to the
domain of a definable map; the point-base convention also applies. -/
theorem restricted_preimage {S : OMinimal} {m d : ℕ} (hd : 0 < d) {U : Set (Point m)}
    {V : Set (Point d)} {f : Point m → Point d} (hf : S.DefMap U f) (hV : S.DefSet V) :
    S.DefSet (U ∩ f ⁻¹' V) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact S.all_zero _
  have h : Test S (fun x : Point m ↦ ∃ v : Point d, (x ∈ U ∧ v = f x) ∧ v ∈ V) :=
    exists_point hm hd ((InverseGraph.map_test (Nat.add_pos_left hm _) hd hf
      (first _ _) (second _ _)).conj
      ((second m d).mem (Nat.add_pos_left hm _) hd hV))
  exact iff_test h (fun x ↦ by simp)

/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:disk-domain), openness, definability and the
entire zero section of the exact domain in the manuscript. -/
theorem domain : IsOpen (base C) ∧ C.S.DefSet (base C) ∧
    IsOpen (disk C) ∧ C.S.DefSet (disk C) ∧
    ∀ b ∈ base C, concatenate b (0 : Point C.k) ∈ disk C := by
  let d := (dim C.m C.k).val
  have hd : 0 < d := (dim C.m C.k).pos
  have hbO : IsOpen (base C) := (position C).1.continuousOn.isOpen_inter_preimage C.base.1
    (C.flow.openDomain.sdiff isClosed_singleton)
  have hz : C.S.DefSet ({0} : Set (Point d)) := by
    exact C.S.defSingleton (n := dim C.m C.k) 0
  have hbD := restricted_preimage hd (position C).2 (C.S.difference C.flow.definableDomain hz)
  obtain ⟨hT,hΦ⟩ := chart C
  have hTc : IsOpen (chartTube C) := C.tube.2.1.preimage (unpack _ _).continuous
  have hΦc : ContinuousOn (chartMap C) (chartTube C) :=
    C.chart.1.continuousOn.comp (unpack _ _).continuous.continuousOn (fun _ h ↦ h)
  have hp := (unpack C.m C.k.val).continuous.fst
  have hsub : IsOpen (disk C) := by
    rw [disk,inter_right_comm]
    exact (hΦc.isOpen_inter_preimage hTc C.flow.openDomain).inter (hbO.preimage hp)
  have hdef : C.S.DefSet (disk C) := by
    rw [disk,inter_right_comm]
    apply Test.conj (show Test C.S (fun z ↦ z ∈ chartTube C ∩ chartMap C ⁻¹' C.Ω) from
      restricted_preimage hd hΦ C.flow.definableDomain)
    rcases Nat.eq_zero_or_pos C.m with hm | hm
    · have hi : Subsingleton (Point C.m) := by rw [hm]; infer_instance
      rcases (base C).eq_empty_or_nonempty with he | hn
      · exact iff_test (Test.true_test C.S _).neg (fun _ ↦ by simp [he])
      · exact iff_test (Test.true_test C.S _) (fun _ ↦ by simp [hn.eq_univ])
    · exact (first C.m C.k.val).mem hd hm hbD
  refine ⟨hbO,hbD,hsub,hdef,?_⟩
  intro b hb
  have hzero : (b,(0 : Point C.k)) ∈ C.T := C.tube.2.2.2 ⟨hb.1,rfl⟩
  have he := C.expression _ hzero
  simp only [map_zero,add_zero] at he
  exact ⟨⟨by simpa only [chartTube,mem_preimage,unpack_cat] using hzero,
    by simpa only [mem_preimage,fstCoord_concat] using hb⟩,by
    change C.Φ (unpack _ _ (concatenate b (0 : Point C.k))) ∈ C.Ω
    rw [unpack_cat,he]
    exact hb.2.1⟩

/-- Lemma 2.59 (nri:s2:noreturn), the potential obtained by subtracting
the value on the zero section of (nri:s2:disk-domain). -/
theorem potential_data : Barrier.Data C.S C.m C.k (base C) (disk C) (potential C) := by
  obtain ⟨ho,hO,hdo,hD,hzero⟩ := domain C
  let d := (dim C.m C.k).val
  have hd : 0 < d := (dim C.m C.k).pos
  let p : Point d → Point d := fun z ↦ C.P (fstCoord C.m C.k.val z)
  have subD : disk C ⊆ chartTube C := fun _ h ↦ h.1.1
  have hph : MapsTo (chartMap C) (disk C) C.Ω := fun _ h ↦ h.2
  have hpo : MapsTo p (disk C) C.Ω := fun _ h ↦ h.1.2.2.1
  have hproj : ContDiff ℝ 1 (fstCoord C.m C.k.val) := (unpack C.m C.k.val).contDiff.fst
  have hrs : ContDiffOn ℝ 1 (chartMap C) (disk C) :=
    C.chart.1.comp (unpack _ _).contDiff.contDiffOn (fun _ hz ↦ hz.1.1)
  have hrp : ContDiffOn ℝ 1 p (disk C) :=
    ((position C).1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp hproj.contDiffOn
      (fun _ h ↦ h.1.2.1)
  have hp : C.S.DefMap (disk C) p := by
    apply map_of_test
    have hproj : Tuple (fun z : Point (d + d) ↦ fstCoord C.m C.k.val (fstCoord d d z)) :=
      fun i ↦ first d d (i.castAdd C.k.val)
    apply iff_test (((first d d).mem (Nat.add_pos_left hd _) hd hD).conj
      (InverseGraph.map_test (Nat.add_pos_left hd _) hd (position C).2 hproj (second d d)))
    intro z
    exact and_congr_right fun hz ↦ and_iff_right hz.1.2.1
  have h₁ : C.S.DefScalar (disk C) (C.F ∘ chartMap C) :=
    RankAux.compose_def hd (C.S.defMap_subset hd hd (chart C).2 hD subD) C.flow.definableF hph
  have h₂ : C.S.DefScalar (disk C) (C.F ∘ p) :=
    RankAux.compose_def hd hp C.flow.definableF hpo
  have hval : Test C.S (fun z : Point (d + 1) ↦ ∃ q : ℝ,
      (fstCoord d 1 z ∈ disk C ∧ q = (C.F ∘ p) (fstCoord d 1 z)) ∧
      fstCoord d 1 z ∈ disk C ∧ last d 1 z 0 + q = (C.F ∘ chartMap C) (fstCoord d 1 z)) := by
    apply exists_real (Nat.succ_pos d)
    exact (ScalarCounts.value_test (Nat.succ_pos _) h₂ ((first d 1).lift 1)
      (second (d + 1) 1 0)).conj
      (ScalarCounts.value_test (Nat.succ_pos _) h₁ ((first d 1).lift 1)
        (((second d 1 0).lift 1).add (second (d + 1) 1 0)))
  have hg : C.S.DefScalar (disk C) (potential C) := by
    apply scalar_of_test
    apply iff_test hval
    intro z
    constructor
    · rintro ⟨_,⟨hb,rfl⟩,_,he⟩
      exact ⟨hb,eq_sub_iff_add_eq.mpr he⟩
    · rintro ⟨hb,he⟩
      exact ⟨_,⟨hb,rfl⟩,hb,eq_sub_iff_add_eq.mp he⟩
  refine ⟨⟨ho,hO⟩,⟨hdo,hD,?_⟩,hzero,⟨(C.flow.regular.comp hrs hph).sub
    (C.flow.regular.comp hrp hpo),hg⟩,?_⟩
  · intro z hz
    exact ⟨_,hz.1.2,_,mem_univ _,split_coords z⟩
  · intro b hb
    have he := C.expression (b,0) (C.tube.2.2.2 ⟨hb.1,rfl⟩)
    simp [potential,chartMap,unpack_cat,he,fstCoord_concat]

#print axioms potential_data
#print axioms base
#print axioms disk
#print axioms potential
#print axioms chartMap
#print axioms chartTube

#print axioms domain

#print axioms position
#print axioms chart
#print axioms restricted_preimage
end DefinableGradient.Barrier.NoReturn
