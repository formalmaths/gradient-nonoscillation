module

public import DefinableGradient.LiftPayBound

/-! # The prescribed projection on the positive cylinder -/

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
/-- Lemma 4.11 (nri:pk:lift, eq:lift-factor). The columns of the prescribed
projection are affine functions of the base and height. -/
theorem projection_column (hy : y ∈ cylinder C.U (Ioi 0)) (i j : Fin (C.m + 1)) :
    let e : Point (C.m + 1) := toLp 2 (Pi.single j 1)
    C.proj y i j =
      pair (Lift.last y • base e - Lift.last e • base y) (Lift.last e) i := by
  intro e
  have hp : pair (base e) (Lift.last e) = e := (splitHomeo C.m).apply_symm_apply _
  have he := C.action y hy (base e) (Lift.last e)
  rw [hp] at he
  have h := congrArg (fun v : Point (C.m + 1) ↦ v i) he
  change (C.proj y *ᵥ Pi.single j 1) i = _ at h
  rw [mulVec_single_one] at h
  exact h

/-- Lemma 4.11 (nri:pk:lift, eq:lift-factor). C¹ regularity of the projection
on the full cylinder follows column by column. -/
theorem projection_smooth (hU : U ∈ C.family) :
    ContDiffOn ℝ 1 C.proj (cylinder U (Ioi 0)) := by
  rw [← FrameSmooth.unpack_matrix C.proj]
  apply (FrameSmooth.readMatrix _ _).contDiff.comp_contDiffOn
  apply contDiffOn_euclidean.mpr
  intro k
  let ij := finProdFinEquiv.symm k
  let e : Point (C.m + 1) := toLp 2 (Pi.single ij.2 1)
  have h : ContDiff ℝ 1 (fun y : Point (C.m + 1) ↦
      pair (Lift.last y • base e - Lift.last e • base y) (Lift.last e)) :=
    (unpack C.m 1).symm.contDiff.comp
      ((((height (m := C.m)).contDiff.smul (contDiff_const (c := base e))).sub
        ((contDiff_const (c := Lift.last e)).smul (foot (m := C.m)).contDiff)).prodMk
          (contDiff_const (c := singletonCoord (Lift.last e))))
  apply (contDiffOn_euclidean.mp h.contDiffOn ij.1).congr
  intro y hy
  exact projection_column C ⟨hU.1 hy.1,hy.2⟩ ij.1 ij.2

/-- Lemma 4.11 (nri:pk:lift, eq:lift-factor). Test each affine column
along with membership in the positive cylinder. -/
theorem projection_def (hU : U ∈ C.family) :
    MDef C.S (cylinder U (Ioi 0)) C.proj := by
  let p := C.m + 1
  let d := p * p
  let e : Fin p → Point p := fun j ↦ toLp 2 (Pi.single j 1)
  let P := fun (y : Point p) (j : Fin p) ↦
    pair (Lift.last y • base (e j) - Lift.last (e j) • base y) (Lift.last (e j))
  have hb : Tuple (fun z : Point (p+d) ↦ base (fstCoord p d z)) :=
    fun j ↦ first p d (j.castAdd 1)
  have hs : Term (fun z : Point (p+d) ↦ Lift.last (fstCoord p d z)) :=
    first p d (Fin.last C.m)
  have ht (j : Fin p) : Tuple (fun z ↦ P (fstCoord p d z) j) := by
    have hr : Tuple (fun z ↦ Lift.last (fstCoord p d z) • base (e j)) :=
      fun i ↦ hs.mul (Formula.const _)
    have hl : Tuple (fun z ↦ Lift.last (e j) • base (fstCoord p d z)) :=
      fun i ↦ (Formula.const _).mul (hb i)
    exact (hr.sub hl).cat (Formula.const _).single
  let A : Point p → Mat p := fun y i j ↦ P y j i
  have ha : Tuple (fun z ↦ flatten (A (fstCoord p d z))) :=
    fun k ↦ ht (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1
  apply map_of_test
  apply iff_test (((hb.mem (Nat.add_pos_left (Nat.succ_pos _) _) C.positiveDim hU.2.1).conj
    ((Formula.const 0).lt hs C.S)).conj ((second p d).eq ha C.S))
  intro z
  apply and_congr_right
  intro hy
  have he : C.proj (fstCoord p d z) = A (fstCoord p d z) :=
    Matrix.ext fun i j ↦ projection_column C ⟨hU.1 hy.1,hy.2⟩ i j
  change _ ↔ Formula.last p d z = flatten (C.proj (fstCoord p d z))
  rw [he]

#print axioms projection_column
#print axioms projection_smooth
#print axioms projection_def

end DefinableGradient.Lift.Sample
