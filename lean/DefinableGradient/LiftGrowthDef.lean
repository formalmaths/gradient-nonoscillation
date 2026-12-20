module

public import DefinableGradient.LiftGrowthBall

/-! # Definability of the signed entries of the scaled differential -/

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
    {i₀ : Fin (C.m + 1)} {s : Bool} {t : ℝ}

open FrameCalc FrameSmooth

/-- Lemma 4.11 (nri:pk:lift, eq:lift-triangular). A partial derivative
of the matrix is one column of the definable Jacobian of its entries. -/
theorem partial_def (ho : IsOpen U) (hc : ContDiffOn ℝ 1 E U)
    (hd : MDef C.S U E) (l : Fin C.m) :
    MDef C.S U (fun b ↦ fderiv ℝ E b (EuclideanSpace.single l 1)) := by
  let p := C.m + 1
  have hp : 0 < p := Nat.succ_pos _
  let d := p*p
  have hpos := Nat.mul_pos hp hp
  let F := flatten ∘ E
  have hJ : C.S.DefMap U (flatten ∘ jacobian F) :=
    RankAux.jacobian_def hpos ho hd (pack_regular (j := 1) hc)
  let idx := fun i : Fin d ↦ finProdFinEquiv (i,l)
  let g := fun b ↦ (toLp 2 (fun i ↦ flatten (jacobian F b) (idx i)) : Point d)
  have hg : C.S.DefMap U g := read_block C (Nat.mul_pos hpos C.positiveDim) hJ idx
  apply map_of_test
  apply iff_test (graph hg (Nat.add_pos_left C.positiveDim d) C.positiveDim
    (first C.m d) (second C.m d))
  intro z
  apply and_congr_right
  intro hz
  let x := fstCoord C.m d z
  let v : Point C.m := EuclideanSpace.single l 1
  have hf : fderiv ℝ F x = (pack p p).comp (fderiv ℝ E x) :=
    (pack p p).fderiv_comp_left ((hc.contDiffAt (ho.mem_nhds hz)).differentiableAt one_ne_zero)
  have he : toEuclideanLin (jacobian F x) v = flatten (fderiv ℝ E x v) := by
    simp only [jacobian,LinearEquiv.apply_symm_apply,ContinuousLinearMap.coe_coe,hf]
    rfl
  have heq : g x = flatten (fderiv ℝ E x v) := by
    rw [← he]
    ext i
    change flatten (jacobian F x) (finProdFinEquiv (i,l)) = (jacobian F x *ᵥ Pi.single l 1) i
    rw [mulVec_single_one,flatten]
    simp only [Equiv.symm_apply_apply]
    rfl
  exact iff_of_eq (congrArg (fun w ↦ Formula.last C.m d z = w) heq)

/-- Lemma 4.11 (nri:pk:lift, before eq:lift-growth). Definability
of each signed normalized entry using the partial derivative, inverse
and the scalar width restricted to the retained open base. -/
theorem score_def (hU : U ∈ C.family) (ho : IsOpen U) (hc : ContDiffOn ℝ 1 E U)
    (hd : MDef C.S U E) (hu : ∀ x ∈ U, (E x).det ≠ 0) (ν : Index C) :
    C.S.DefScalar U (score C E ν) := by
  let p := C.m + 1
  have hp := Nat.succ_pos C.m
  have hm := C.positiveDim
  let i := ν.2.1.val.1
  let j := ν.2.1.val.2
  let M := fun b ↦ fderiv ℝ E b (EuclideanSpace.single ν.1 1) * (E b)⁻¹
  have hM : MDef C.S U M := (partial_def C ho hc hd ν.1).mul (hd.inv hm hp hu) hm hp hp hp
  have hD : C.S.DefScalar U (fun x ↦ M x i j) := by
    have h := RankAux.coord_def hm (Nat.mul_pos hp hp) hM (finProdFinEquiv (i,j))
    simpa only [Function.comp_apply,flatten,Equiv.symm_apply_apply] using h
  let k := C.m + 1
  let x := fstCoord C.m 1
  let w := fun y ↦ Formula.last C.m 1 y 0
  have hn := Nat.add_pos_left hp 2
  let a := second k 2 0
  let r := second k 2 1
  have h := exists_point hp (by decide : 0 < 2) (P := fun y v ↦
    (x y ∈ C.U ∧ v 0 = C.a (x y)) ∧ (x y ∈ U ∧ v 1 = M (x y) i j) ∧
      w y = polarity ν.2.2 * (v 0 * v 1) * (scale C ^ (j.val - i.val))⁻¹)
    ((scalar C.width.2.2 hn hm ((first C.m 1).lift 2) a).conj
      ((scalar hD hn hm ((first C.m 1).lift 2) r).conj
        (((second C.m 1 0).lift 2).eq
          (((Formula.const _).mul (a.mul r)).mul (Formula.const _)) C.S)))
  apply scalar_of_test
  apply iff_test h
  intro y
  change _ ↔ x y ∈ U ∧ w y = polarity ν.2.2 * (C.a (x y) * M (x y) i j) /
    scale C ^ (j.val - i.val)
  rw [div_eq_mul_inv]
  constructor
  · rintro ⟨v,⟨_,ha⟩,⟨hx,hr⟩,he⟩
    exact ⟨hx,by rwa [ha,hr] at he⟩
  rintro ⟨hx,he⟩
  exact ⟨toLp 2 ![C.a (x y),M (x y) i j],⟨hU.1 hx,rfl⟩,⟨hx,rfl⟩,he⟩

#print axioms partial_def
#print axioms score_def

end DefinableGradient.Lift.Sample
