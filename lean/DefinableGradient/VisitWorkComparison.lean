module

public import DefinableGradient.VisitWorkChoice

/-! # The disk comparison for the work-order theorem -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.DiskWork
open Matrix OMinimal Formula Minimum Time NormalChart

variable (C : DiskVisits) {p : ℕ+} {O U E : Set (Point C.m)}
  {φ : Point C.m → Point p}

/-- Lemma 3.41 (lem:s3-work, eq:s3-work-choice). The actual comparison
used for Theorem 3.32. The two rows come from the packet constructed
from φ and 3.17. Every item of Settings 3.20, 3.22 and 3.26 is supplied. -/
def comparison (hO : O ∈ C.family) (ho : IsOpen O) (hc : ContDiffOn ℝ 2 φ O)
    (hb : Bornology.IsBounded (φ '' O)) (hd : C.S.DefMap O φ) :
    Levels.Comparison :=
  let h := packet C hO ho hc hb hd
  let n := h.choose
  let κ := h.choose_spec.choose
  let hκ := h.choose_spec.choose_spec
  let U := hκ.2.choose
  let hU := hκ.2.choose_spec
  let ψ := hU.2.2.2.choose
  let hψ := hU.2.2.2.choose_spec
  let L := level C (U := U) hU.1 hU.2.1 (hU.2.2.1.trans inter_subset_left)
  let ht := restricted_family C hU.1 hU.2.1
  { toProfile := selected L
    T := {E ∈ C.family | E ⊆ U}
    family := ht.1
    slow := ht.2
    pDim := n
    L := κ
    constant := hκ.1
    ψ := ψ
    packet := ⟨hψ.1,hψ.2.1,hψ.2.2.1⟩
    Y := fun z ↦ (pulled C z).1
    Z := fun z ↦ (pulled C z).2
    tangent := fun _ _ ↦ Rotation.act_one _
    visits := fun V ↦ L.DK ∩ (V ×ˢ C.Sdisk)
    restriction := fun _ _ ↦ rfl
    p := fun z ↦ ‖fderiv ℝ ψ z.1 (pulled C z).1‖
    speed := fun _ _ ↦ rfl
    inequalities := by
      intro ε hε
      obtain ⟨V,hV,hs,hb⟩ := hψ.2.2.2.2 _ hε
      exact ⟨V,⟨hV,hs⟩,fun z hz ↦ hb z.1 hz.2.1 z.2 hz.2.2 hz.1.1.1⟩ }

/-- Lemma 3.41 (lem:s3-work, eq:s3-work-choice). Recover the common
base and derivative domination from this comparison for the original φ. -/
theorem comparison_base (hO : O ∈ C.family) (ho : IsOpen O) (hc : ContDiffOn ℝ 2 φ O)
    (hb : Bornology.IsBounded (φ '' O)) (hd : C.S.DefMap O φ) :
    let A := comparison C hO ho hc hb hd
    A.U ∈ C.family ∧ A.U ⊆ C.W ∩ O ∧
      ∀ v ∈ A.U, ∀ c : Point C.m, ‖fderiv ℝ φ v c‖ ≤ ‖fderiv ℝ A.ψ v c‖ := by
  have h := (packet C hO ho hc hb hd).choose_spec.choose_spec.2.choose_spec
  exact ⟨h.1,h.2.2.1,h.2.2.2.choose_spec.2.2.2.1⟩

#print axioms comparison
#print axioms comparison_base

end DefinableGradient.Visits.DiskWork
