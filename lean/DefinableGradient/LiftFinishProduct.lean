module

public import DefinableGradient.LiftFinishCylinder

/-! # Regularity and definability of the lifted product -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Sample
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace
variable (C : DataLift) {b c : Point C.m} {y z v : Point (C.m + 1)}
    {Y : Mat (C.m + 1)} {i : Fin C.q}
    {U S : Set (Point C.m)}
    {E : Point C.m → Mat (C.m + 1)} {l : Fin C.m} {i' j : Fin (C.m + 1)}
    {π : Fin (C.m + 1) → Fin C.q} {υ : Fin (C.m + 1) → Point C.m → Point (C.m + 1)}
    {w : Point C.m → Point (C.m + 1)}
open Bands
open Rows

open FrameCalc
/-- Lemma 4.11 (nri:pk:lift, eq:lift-factor). The lifted matrix on the
product of the retained base and the entire positive half-line. -/
theorem lifted_product (hU : U ∈ C.family) (hc : ContDiffOn ℝ 1 E U)
    (hd : C.S.DefMap U (flatten ∘ E)) :
    let L := fun y ↦ E (base y) * C.proj y
    ContDiffOn ℝ 1 L (cylinder U (Ioi 0)) ∧ C.S.DefMatrix (cylinder U (Ioi 0)) L := by
  intro L
  have hp := Nat.succ_pos C.m
  have hb : MDef C.S (cylinder U (Ioi 0)) (E ∘ base) := by
    let p := C.m + 1
    let d := p * p
    have ht : Tuple (fun z : Point (p+d) ↦ base (fstCoord p d z)) :=
      fun j ↦ first p d (j.castAdd 1)
    have hs : Term (fun z : Point (p+d) ↦ Lift.last (fstCoord p d z)) :=
      first p d (Fin.last C.m)
    apply map_of_test
    apply iff_test ((graph hd (Nat.add_pos_left hp d) C.positiveDim ht (second _ _)).conj
      ((Formula.const 0).lt hs C.S))
    exact fun _ ↦ ⟨fun ⟨⟨hu,he⟩,hr⟩ ↦ ⟨⟨hu,hr⟩,he⟩,fun ⟨⟨hu,hr⟩,he⟩ ↦ ⟨⟨hu,he⟩,hr⟩⟩
  have he : ContDiffOn ℝ 1 (E ∘ base) (cylinder U (Ioi 0)) :=
    hc.comp foot.contDiff.contDiffOn (fun _ hw ↦ hw.1)
  exact ⟨smooth_mul he (projection_smooth C hU),hb.mul (projection_def C hU) hp hp hp hp⟩

#print axioms lifted_product

end DefinableGradient.Lift.Sample
