module

public import DefinableGradient.DiskMetricGraph

/-! # Definability of the stacked map on the open restriction -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored)

/-- Lemma 3.16 (lem:disk-metric), graph of the chord and all columns of
the frame on the restricted product. Substitute the given branch into
the jet using Lemma 3.15's chord test. -/
theorem stack_def {O} (ho : O ∈ C.family) (hs : O ⊆ C.W) :
    DefPairMap C.S (O ×ˢ C.D) (stack C) := by
  apply product_graph C.positiveDim
  intro n y z q hn hy hz hq
  let d := (dim C.m C.k).val
  let a := C.k.val * d
  let v := fun x ↦ fstCoord d a (q x)
  let L := fun x ↦ last d a (q x)
  have hv : Tuple v := fun i ↦ hq (i.castAdd a)
  have hL : Tuple L := fun i ↦ hq (i.natAdd d)
  have ht : Test C.S (fun x ↦ ∃ r : ℝ, (y x ∈ C.U ∧ r = C.a (y x)) ∧
      ∃ u : Point C.m, ((y x,z x) ∈ C.W ×ˢ C.D ∧ u = C.b (y x,z x)) ∧
      ((y x,r,gradient C.a (y x),z x,u) ∈ C.𝓥 ∧
        v x = C.𝓦 (y x,r,gradient C.a (y x),z x,u)) ∧
      u ∈ C.U ∧ L x = flatten (C.N u)ᵀ) := by
    apply exists_real hn
    have h₁ := Nat.succ_pos n
    apply (scalar C.width.2.2 h₁ C.positiveDim (hy.lift 1) (second n 1 0)).conj
    apply exists_point h₁ C.positiveDim
    have h₂ := Nat.add_pos_left h₁ C.m
    have h₃ := graph (Rows.packed_def C.foot.2.2) h₂ (dim C.m C.k).pos
      (((hy.cat hz).lift 1).lift C.m) (second _ C.m)
    simp only [Rows.packed,mem_preimage,Rows.joint,Function.comp_apply,unpack_cat] at h₃
    apply h₃.conj
    apply Test.conj
    · apply ProfileJet.chord_test C.toDisk h₂ ((hy.lift 1).lift C.m) ((second n 1 0).lift C.m)
        (second _ C.m) ((hv.lift 1).lift C.m)
    · exact frame_columns_test C h₂ (second _ C.m) ((hL.lift 1).lift C.m)
  apply iff_test ((hy.mem hn C.positiveDim ho.2.1).conj ht)
  intro x
  have he (hx : (y x,z x) ∈ C.W ×ˢ C.D) :=
    (C.lift.2.2 _ hx.1 _ hx.2).1
  change _ ↔ (y x,z x) ∈ O ×ˢ C.D ∧ q x =
    concatenate (C.𝓦 (C.ξ (y x,z x))) (flatten (C.N (C.b (y x,z x)))ᵀ)
  constructor
  · rintro ⟨h,_,⟨_,rfl⟩,_,⟨hx,rfl⟩,⟨_,hv'⟩,_,hl'⟩
    refine ⟨⟨h,hx.2⟩,?_⟩
    rw [he hx,← hv',← hl']
    exact (split_coords _).symm
  · rintro ⟨hx,h⟩
    have hw : (y x,z x) ∈ C.W ×ˢ C.D := ⟨hs hx.1,hx.2⟩
    have hh := C.lift.1 hw
    rw [he hw] at hh h
    exact ⟨hx.1,_,⟨ho.1 hx.1,rfl⟩,_,⟨hw,rfl⟩,⟨hh,by unfold v; rw [h,fstCoord_concat]⟩,
      C.foot.2.1 hw,by unfold L; rw [h,last_concat]⟩

#print axioms stack_def

end DefinableGradient.NormalChart.DiskMetric
