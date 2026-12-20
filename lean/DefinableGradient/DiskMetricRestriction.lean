module

public import DefinableGradient.DiskMetricStackDef
public import DefinableGradient.LocalEnd

/-! # Complete open family and product for the row selection -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:selection), the family
restricted to the open member O is complete on O. -/
theorem family_on {O} (ho : O ∈ C.family) (hO : IsOpen O) :
    CompleteOpenFamily (m := ⟨C.m,C.positiveDim⟩) C.S O {E ∈ C.family | E ⊆ O} := by
  have ht := C.toWidth.complete_family
  refine ⟨hO,ho.2.1,fun _ h ↦ ⟨h.2,h.1.2.1⟩,fun _ h ↦ ht.full _ h.1,?_,?_⟩
  · intro E he F hf D hd hD hs
    exact ⟨ht.supersets E he.1 F hf.1 D (hd.trans ho.1) hD hs,hd⟩
  · intro E he hd
    rcases ht.choice E (he.trans ho.1) hd with h | h
    · exact Or.inl ⟨h,he⟩
    · have hh : O ∩ (C.U \ E) = O \ E := by
        ext y
        exact ⟨fun hy ↦ ⟨hy.1,hy.2.2⟩,fun hy ↦ ⟨hy.1,ho.1 hy.1,hy.2⟩⟩
      exact Or.inr ⟨hh ▸ ht.inter_mem ho h,sdiff_subset⟩

/-- Lemma 3.16 (lem:disk-metric, eq:disk:selection), all the hypotheses
on the disk and the definable product domain required by Lemma 3.10. -/
theorem domain {O} (ho : O ∈ C.family) :
    C.D.Nonempty ∧ Bornology.IsBounded C.D ∧ IsOpen C.D ∧ C.S.DefSet C.D ∧
      C.S.DefSet ((fun x ↦ concatenate x.1 x.2) '' (O ×ˢ C.D)) ∧
      ∀ t : ℝ, DefPairMap C.S (O ×ˢ C.D) (fun _ ↦ singletonCoord t) := by
  have hk : 0 < C.K + 1 := by linarith [C.hK]
  have hd : C.S.DefSet C.D := by
    rw [C.disk]
    exact C.S.defBall (n := C.k) _ hk
  refine ⟨by rw [C.disk]; exact ⟨0,Metric.mem_ball_self hk⟩,
    by rw [C.disk]; exact Metric.isBounded_ball,by rw [C.disk]; exact Metric.isOpen_ball,hd,?_,?_⟩
  · have hn := Nat.add_pos_left C.positiveDim C.k.val
    apply iff_test (((first C.m C.k.val).mem hn C.positiveDim ho.2.1).conj
      ((second C.m C.k.val).mem hn C.k.pos hd))
    intro x
    constructor
    · intro h
      exact ⟨(fstCoord _ _ x,last _ _ x),h,split_coords x⟩
    · rintro ⟨⟨y,z⟩,hx,rfl⟩
      simp only [fstCoord_concat,last_concat]
      exact hx
  · intro t
    apply product_graph C.positiveDim
    intro n y z v hn hy hz hv
    exact ((hy.mem hn C.positiveDim ho.2.1).conj (hz.mem hn C.k.pos hd)).conj
      (hv.eq (fun _ ↦ Formula.const t) C.S)

#print axioms family_on
#print axioms domain

end DefinableGradient.NormalChart.DiskMetric
