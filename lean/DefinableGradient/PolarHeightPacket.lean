module

public import DefinableGradient.PolarHeightHorizontal
public import DefinableGradient.ExceptionalProfileDef

/-! # Definability of the transverse and tangent matrices on the cylinder -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Height
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open FrameRows ExteriorOrder

variable (C : Excursions.Data) {t : ℝ} {y : Point C.m}

open FrameCalc FrameSmooth

/-- Theorem 4.8 (nri:polar, eq:polar-flat). Both component
matrices are definable in positive base dimension. -/
theorem definable (hm : 0 < C.m) :
    C.S.DefMap C.U (flatten ∘ transverse C) ∧ C.S.DefMap C.U (flatten ∘ jacobian C.h) := by
  have hk := C.k.pos
  have hj : MDef C.S C.U (jacobian C.h) :=
    RankAux.jacobian_def hk C.base.1 C.graph.2.1 (C.graph.1.of_le (by norm_num))
  have hn : MDef C.S C.U (a := C.m + C.k.val) (b := C.k.val) C.N := C.frame.2
  refine ⟨?_,hj⟩
  have hv := hn.combine hj hm (Nat.mul_pos (Nat.add_pos_right _ hk) hk) (Nat.mul_pos hk hm)
    (fun N J ↦ lower C.m C.k.val N - J * upper C.m C.k.val N) (by
      intro n X Y hx hy
      have hu : Terms (fun z ↦ upper C.m C.k.val (X z)) :=
        fun i j ↦ hx (i.castAdd C.k.val) j
      exact fun i j ↦ (hx (i.natAdd C.m) j).sub ((hy.mul hu) i j))
  exact hv


/-- Theorem 4.8 (nri:polar, eq:polar-flat). The concatenated
matrix entries, in dimension k²+km = kd. -/
def pair (x : Point (C.m + 1)) :=
  concatenate (flatten (transverse C (fstCoord C.m 1 x)))
    (flatten (jacobian C.h (fstCoord C.m 1 x)))

/-- Theorem 4.8 (nri:polar, eq:polar-flat). The paired observation
on the cylinder is constant for m = 0. -/
theorem pair_def : C.S.DefMap C.polarDomain (pair C) := by
  let a := C.k.val * C.k.val
  let b := C.k.val * C.m
  let q := C.m + 1
  have hq : 0 < q := Nat.succ_pos _
  have hn := Nat.add_pos_left hq (a+b)
  have hD := (PolarTests.domain_data C).2
  apply map_of_test
  have h := (first q (a+b)).mem hn hq hD
  by_cases hm : 0 < C.m
  · obtain ⟨hf,hj⟩ := definable C hm
    have hu : Tuple (fun x ↦ fstCoord a b (last q (a+b) x)) :=
      fun i ↦ second q (a+b) (i.castAdd b)
    have hv : Tuple (fun x ↦ last a b (last q (a+b) x)) :=
      fun i ↦ second q (a+b) (i.natAdd a)
    have hy : Tuple (fun x ↦ fstCoord C.m 1 (fstCoord q (a+b) x)) :=
      fun i ↦ first q (a+b) (i.castAdd 1)
    apply iff_test (h.conj ((InverseGraph.map_test hn (Nat.mul_pos C.k.pos C.k.pos)
      hf hy hu).conj (InverseGraph.map_test hn (Nat.mul_pos C.k.pos hm) hj hy hv)))
    intro x
    constructor
    · rintro ⟨hx,⟨_,h₁⟩,_,h₂⟩
      exact ⟨hx,(split_coords (n := a) (m := b) _).symm.trans (by rw [h₁,h₂]; rfl)⟩
    rintro ⟨hx,he⟩
    unfold pair at he
    erw [he,fstCoord_concat,last_concat]
    exact ⟨hx,⟨hx.1,rfl⟩,hx.1,rfl⟩
  have hzero := Nat.eq_zero_of_not_pos hm
  have : Subsingleton (Point C.m) := by rw [hzero]; infer_instance
  have hp : Tuple (fun _ : Point (q + (a+b)) ↦ pair C 0) := fun _ ↦ Formula.const _
  apply iff_test (h.conj ((second _ _).eq hp C.S))
  intro x
  have he : pair C (fstCoord q (a+b) x) = pair C 0 := by
    unfold pair
    rw [Subsingleton.elim (fstCoord C.m 1 (fstCoord q (a+b) x)) (fstCoord C.m 1 0)]
  rw [he]

#print axioms definable
#print axioms pair
#print axioms pair_def

end DefinableGradient.Polar.Height
