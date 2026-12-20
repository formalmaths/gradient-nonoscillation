module

public import DefinableGradient.ReturnDiskFootData

/-! # The open domain for the additional differential rows -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.DiskWork
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

variable (C : Anchored) {q : ℕ} {Z : Point C.m → Point q} {W N : Set (Point C.m)}
    {y : Point C.m} {R ε : ℝ}
local notation "𝓘" => Icc (1 / 2 : ℝ) 1

/-- Lemma 6.5 (lem:return-work, nri:extra). Restrict the graph of the
extra list to the intersection of its domain with N × I. Encode the
real radial parameter by its single Euclidean coordinate. -/
theorem extra_domain (hn : N ∈ C.family) (hd : DefProduct C.S (extraDomain C W))
    (hf : Cap.DefGraph C.S (extraDomain C W) (extra C Z)) :
    let D := {z : Point C.m × Point 1 |
      (z.1, z.2 0) ∈ extraDomain C W ∩ (N ×ˢ C.I)}
    C.S.DefSet ((fun x ↦ concatenate x.1 x.2) '' D) ∧
    DefPairMap C.S D (fun z ↦ extra C Z (z.1, z.2 0)) := by
  intro D
  let A := extraDomain C W ∩ (N ×ˢ C.I)
  have hs : C.S.DefSet (Cap.pair '' A) := by
    have h₁ : Test C.S (fun x ↦ x ∈ Cap.pair '' extraDomain C W) := hd
    apply iff_test (h₁.conj ((first C.m 1).mem (Nat.succ_pos C.m) C.positiveDim hn.2.1))
    intro x
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,hx⟩
      rw [Cap.pair,fstCoord_concat] at hx
      exact ⟨z,⟨hz,hx,hz.1.2⟩,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,hz.1,rfl⟩,by rw [Cap.pair,fstCoord_concat]; exact hz.2.1⟩
  have hg : Cap.DefGraph C.S A (extra C Z) :=
    EnergyBands.graph_iff.mpr (C.S.defMap_subset (Nat.succ_pos _) (Nat.succ_pos _)
      (EnergyBands.graph_iff.mp hf) hs (image_mono inter_subset_left))
  have he (z : Point 1) : singletonCoord (z 0) = z := by
    ext i
    exact congrArg (fun j ↦ z j) (Subsingleton.elim 0 i)
  constructor
  · convert hs using 1
    ext x
    constructor
    · rintro ⟨⟨y,z⟩,h,rfl⟩
      exact ⟨(y,z 0),h,by simp only [Cap.pair,he]⟩
    · rintro ⟨⟨y,r⟩,h,rfl⟩
      exact ⟨(y,singletonCoord r),h,rfl⟩
  · unfold DefPairMap
    convert hg using 1
    apply iff_of_eq
    apply congrArg C.S.DefSet
    ext x
    constructor
    · rintro ⟨⟨y,z⟩,h,rfl⟩
      exact ⟨(y,z 0),h,by simp only [Cap.pair,he]⟩
    · rintro ⟨⟨y,r⟩,h,rfl⟩
      exact ⟨(y,singletonCoord r),h,rfl⟩

#print axioms extra_domain

end DefinableGradient.Return.DiskWork
