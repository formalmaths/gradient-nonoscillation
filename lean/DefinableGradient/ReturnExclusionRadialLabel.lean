module

public import DefinableGradient.ReturnExclusionRadialIso
public import DefinableGradient.ReturnExclusionRoot
public import DefinableGradient.ReturnExclusionInverseDomain

/-! # The joint argument of the inverse label on the radial family -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Levels Cover


open Bands

variable (D : CapData) {S : AtlasInput D → ℝ} {n : ℕ}
    {w : Point n → Point D.C.k} {b E s : Point n → ℝ}
    {Y : Point n → Point (D.C.m + 1)}

/-- Proposition 6.8 (prop:return, eq:return-radial-count). Parameter
substitution in the joint attained-set graph of the inverse label. -/
theorem radial_label_test (hS : AtlasGraph D (singletonCoord ∘ S))
    (hn : 0 < n) (hw : Tuple w) (hb : Term b) (hy : Tuple Y) (he : Term E) (hs : Term s) :
    Test D.C.S (fun t ↦ ((w t, b t), Y t, E t) ∈ D.attained ∧
      S ((w t, b t), Y t, E t) = s t) := by
  have h : D.C.S.DefScalar {x | Atlas.read D x ∈ D.attained} (S ∘ Atlas.read D) :=
    (Atlas.graph_iff D _).mp hS
  apply iff_test (scalar h hn (Nat.add_pos_left (Nat.succ_pos _) _)
    ((hw.cat hb.single).cat (hy.cat he.single)) hs)
  intro t
  let x : AtlasInput D := ((w t,b t),Y t,E t)
  change (Atlas.read D (Atlas.input D x) ∈ D.attained ∧
    s t = S (Atlas.read D (Atlas.input D x)))
    ↔ (x ∈ D.attained ∧ S x = s t)
  rw [Atlas.read_input,eq_comm]

/-- Proposition 6.8 (prop:return, eq:return-radial-count). Test any
joint subset of the attained set using the same four coordinate
blocks as the inverse label. -/
theorem radial_slice_test {A : Set (AtlasInput D)}
    (hd : D.C.S.DefSet (Atlas.input D '' A)) (hn : 0 < n) (hw : Tuple w)
    (hb : Term b) (hy : Tuple Y) (he : Term E) :
    Test D.C.S (fun t ↦ ((w t, b t), Y t, E t) ∈ A) := by
  apply iff_test (((hw.cat hb.single).cat (hy.cat he.single)).mem hn
    (Nat.add_pos_left (Nat.succ_pos _) _) hd)
  intro t
  have hi : Function.Injective (Atlas.input D) :=
    Function.LeftInverse.injective (Atlas.read_input D)
  change Atlas.input D ((w t,b t),Y t,E t) ∈ Atlas.input D '' A ↔ _
  exact hi.mem_set_image

#print axioms radial_label_test
#print axioms radial_slice_test

end DefinableGradient.Polar.Exclusion
