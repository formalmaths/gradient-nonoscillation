module

public import DefinableGradient.GradientDef
public import DefinableGradient.GraphChart
public import DefinableGradient.FrameTest
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Definable Jacobians and pullback metrics in Proposition 2.52 -/

@[expose] public section
noncomputable section
open Set WithLp Matrix
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.NormalChart
open Time Formula Minimum OMinimal

namespace RankAux
variable {𝓢 : OMinimal} {m d k q : ℕ} {U : Set (Point m)} {P : Point m → Point d}

/-- Proposition 2.52 (nri:s2:blocks). Every map from a subset of the
zero-dimensional point has an empty or singleton graph. -/
theorem point_def (𝓢 : OMinimal) (U : Set (Point 0)) (P : Point 0 → Point d) :
    𝓢.DefMap U P := by
  rcases U.eq_empty_or_nonempty with rfl | hn
  · simpa [DefMap, Test] using (Test.true_test 𝓢 (0 + d)).neg
  let a := concatenate (0 : Point 0) (P 0)
  have ha : Tuple (fun _ : Point (0 + d) ↦ a) := fun i ↦ Formula.const _
  apply iff_test (Q := fun x ↦ x ∈ (fun y ↦ concatenate y (P y)) '' U)
    ((Formula.identity _).eq ha 𝓢)
  intro x
  constructor
  · exact fun h ↦ ⟨0, hn.eq_univ.symm ▸ mem_univ _, h.symm⟩
  · rintro ⟨y, _, rfl⟩
    rw [Subsingleton.elim y 0]

/-- Proposition 2.52 (nri:s2:blocks), each coordinate of a definable map. -/
theorem coord_def (hm : 0 < m) (hd : 0 < d) (hf : 𝓢.DefMap U P) (i : Fin d) :
    𝓢.DefScalar U (fun x ↦ P x i) := by
  let Q := fun (z : Point (m + 1)) (v : Point d) ↦
    (fstCoord m 1 z ∈ U ∧ v = P (fstCoord m 1 z)) ∧ last m 1 z 0 = v i
  have ht : Test 𝓢 (fun z ↦ ∃ v, Q z v) :=
    exists_point (Nat.succ_pos _) hd (P := Q)
      ((graph hf (Nat.add_pos_right _ hd) hm ((first m 1).lift d) (second _ _)).conj
        (((second m 1 0).lift d).eq (second _ _ i) 𝓢))
  apply scalar_of_test
  apply iff_test ht
  intro z
  exact ⟨fun ⟨_, ⟨hx, rfl⟩, he⟩ ↦ ⟨hx, he⟩, fun h ↦ ⟨_, ⟨h.1, rfl⟩, h.2⟩⟩

/-- Proposition 2.52 (eq:rank-bounds), the row of the Jacobian is the
gradient of the corresponding coordinate of the position map. -/
theorem jacobian_entry {x : Point m} (hd : DifferentiableAt ℝ P x) (i : Fin d) (l : Fin m) :
    jacobian P x i l = gradient (fun y ↦ P y i) x l := by
  let e : Point m := EuclideanSpace.single l 1
  let π := (EuclideanSpace.proj i : Point d →L[ℝ] ℝ)
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • e) e 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x
  have hD : HasFDerivAt P (fderiv ℝ P x) (x + (0 : ℝ) • e) := by
    rw [zero_smul, add_zero]
    exact hd.hasFDerivAt
  have hcoord : DifferentiableAt ℝ (fun y ↦ P y i) x :=
    π.differentiableAt.comp x hd
  have hder : HasDerivAt (fun t : ℝ ↦ P (x + t • e) i) (fderiv ℝ P x e i) 0 :=
    π.hasFDerivAt.comp_hasDerivAt 0 (hD.comp_hasDerivAt 0 hline)
  have he : Matrix.toEuclideanLin (jacobian P x) e = fderiv ℝ P x e := by
    simp only [jacobian, LinearEquiv.apply_symm_apply, ContinuousLinearMap.coe_coe]
  refine Eq.trans ?_ (hder.unique (GradientGraph.coordinate hcoord l))
  rw [← he]
  change jacobian P x i l = (jacobian P x *ᵥ Pi.single l 1) i
  rw [Matrix.mulVec_single_one]
  rfl

/-- Proposition 2.52 (nri:s2:blocks), a definable C¹ map on an open
domain has a definable rectangular Jacobian, including for m = 0. -/
theorem jacobian_def (hd : 0 < d) (ho : IsOpen U)
    (hp : 𝓢.DefMap U P) (hc : ContDiffOn ℝ 1 P U) :
    𝓢.DefMap U (flatten ∘ jacobian P) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact point_def _ _ _
  let a := m + d * m
  have ha : 0 < a := Nat.add_pos_left hm _
  let x := fstCoord m (d * m)
  let y := last m (d * m)
  let r := fun (i : Fin d) (z : Point a) ↦
    (toLp 2 (fun l : Fin m ↦ y z (finProdFinEquiv (i,l))) : Point m)
  have hrow (i : Fin d) : Test 𝓢 (fun z ↦ x z ∈ U ∧
      r i z = gradient (fun w ↦ P w i) (x z)) := by
    have hg := gradient_def 𝓢 (n := ⟨m,hm⟩) ho (contDiffOn_euclidean.mp hc i)
      (coord_def hm hd hp i)
    exact graph hg ha hm (first _ _) (fun l ↦ second _ _ (finProdFinEquiv (i,l)))
  have htest := ((first m (d * m)).mem ha hm (𝓢.domain hp)).conj (Test.all _ hrow)
  apply map_of_test
  apply iff_test htest
  intro z
  apply and_congr_right
  intro hx
  have hx' : DifferentiableAt ℝ P (x z) :=
    (hc.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds hx)
  constructor
  · intro h
    apply PiLp.ext
    intro c
    obtain ⟨⟨i, l⟩, rfl⟩ := finProdFinEquiv.surjective c
    simp only [Function.comp_apply, flatten, ofLp_toLp, Equiv.symm_apply_apply]
    exact (congrArg (fun v : Point m ↦ v l) (h i).2).trans (jacobian_entry hx' i l).symm
  · intro h i
    refine ⟨hx, PiLp.ext fun l ↦ ?_⟩
    change last m (d * m) z (finProdFinEquiv (i,l)) = _
    rw [h]
    simp only [Function.comp_apply, flatten, ofLp_toLp, Equiv.symm_apply_apply]
    exact jacobian_entry hx' i l

#print axioms point_def
#print axioms coord_def
#print axioms jacobian_entry
#print axioms jacobian_def

/-- Proposition 2.52 (eq:rank-bounds), the entries of a pullback matrix
are polynomial expressions in the rectangular derivative and ambient metric. -/
theorem pullback_tuple {v : Point k → Point (d * m)} {w : Point k → Point (d * d)}
    (hv : Tuple v) (hw : Tuple w) : Tuple (fun z ↦ flatten
      ((unflat d m (v z))ᵀ * unflat d d (w z) * unflat d m (v z))) := by
  let D := fun z ↦ unflat d m (v z)
  let M := fun z ↦ unflat d d (w z)
  have h (i : Fin m) (j : Fin d) : Term (fun z ↦ ((D z)ᵀ * M z) i j) :=
    Term.sum (p := fun l z ↦ D z l i * M z l j)
      (fun l ↦ (hv (finProdFinEquiv (l,i))).mul (hw (finProdFinEquiv (l,j))))
  intro c
  let i := (finProdFinEquiv.symm c).1
  let j := (finProdFinEquiv.symm c).2
  exact Term.sum (p := fun l z ↦ ((D z)ᵀ * M z) i l * D z l j)
    (fun l ↦ (h i l).mul (hv (finProdFinEquiv (l,j))))

/-- Proposition 2.52 (nri:s2:blocks), project out the definable
Jacobian and ambient metric in the polynomial expression for g. -/
theorem pullback_def (hd : 0 < d) (ho : IsOpen U)
    (hp : 𝓢.DefMap U P) (hc : ContDiffOn ℝ 1 P U) {M : Point m → Mat d}
    (hM : 𝓢.DefMap U (flatten ∘ M)) :
    𝓢.DefMatrix U (fun u ↦ (jacobian P u)ᵀ * M u * jacobian P u) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact point_def _ _ _
  let a := m + m * m
  have ha : 0 < a := Nat.add_pos_left hm _
  let x := fstCoord m (m * m)
  let y := last m (m * m)
  have hD := jacobian_def hd ho hp hc
  have htest : Test 𝓢 (fun z ↦ ∃ v : Point (d * m),
      (x z ∈ U ∧ v = flatten (jacobian P (x z))) ∧ ∃ w : Point (d * d),
      (x z ∈ U ∧ w = flatten (M (x z))) ∧
      y z = flatten ((unflat d m v)ᵀ * unflat d d w * unflat d m v)) := by
    apply exists_point ha (Nat.mul_pos hd hm)
    have hb := Nat.add_pos_left ha (d * m)
    apply Test.conj (graph hD hb hm ((first m (m * m)).lift _) (second _ _))
    apply exists_point hb (Nat.mul_pos hd hd)
    have hb' := Nat.add_pos_left hb (d * d)
    exact (graph hM hb' hm (((first m (m * m)).lift _).lift _) (second _ _)).conj
      ((((second m (m * m)).lift (d * m)).lift (d * d)).eq
        (pullback_tuple (m := m) (d := d) ((second a (d * m)).lift (d * d)) (second _ _)) 𝓢)
  unfold DefMatrix
  apply map_of_test
  apply iff_test htest
  intro z
  constructor
  · rintro ⟨_, ⟨hx, rfl⟩, _, ⟨_, rfl⟩, hy⟩
    rw [unflat_flatten, unflat_flatten] at hy
    exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨_, ⟨hx, rfl⟩, _, ⟨hx, rfl⟩, by rw [unflat_flatten, unflat_flatten]; exact hy⟩

#print axioms pullback_tuple
#print axioms pullback_def
end RankAux

end DefinableGradient.NormalChart
