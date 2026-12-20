module

public import DefinableGradient.ExteriorDifferential
public import DefinableGradient.GraphDirection
public import DefinableGradient.RankBounds
public import DefinableGradient.FrameMatrixDef
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Lemma 7.4 (lem:exterior-decay), the three definable maps on the punctured ball -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace DefinableGradient.Exterior
open Formula Minimum OMinimal NormalChart Time

variable {n : ℕ+} {R : ℝ} {S : OMinimal} {M Q N : Point n → Mat n} {j : Point n → Point n}
    {V : Set (Point n)}

/-- Lemma 7.4 (lem:exterior-decay). In the graph of
inversion multiply by the nonzero squared norm on V. -/
theorem inversion_def (hV : S.DefSet V) (hv : ∀ y ∈ V, y ≠ 0)
    (hj : ∀ y ∈ V, j y = ‖y‖ ^ (-2 : ℝ) • y) :
    S.DefMap V j := by
  have hx := first n.val n.val
  have hy := second n.val n.val
  have hp : Tuple (fun z ↦ ‖fstCoord n.val n.val z‖ ^ 2 • last n.val n.val z) :=
    fun i ↦ hx.sq.mul (hy i)
  apply map_of_test
  apply iff_test ((hx.mem (Nat.add_pos_left n.pos _) n.pos hV).conj (hp.eq hx S))
  intro z
  apply and_congr_right
  intro hz
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hv _ hz))
  rw [hj _ hz, Real.rpow_neg (norm_nonneg _), Real.rpow_two, eq_inv_smul_iff₀ hn]

#print axioms inversion_def

/-- Lemma 7.4 (lem:exterior-decay). The reflection is
the identity minus twice the outer product of j(y) and y. -/
theorem reflection_def (hd : S.DefMap V j)
    (hj : ∀ y ∈ V, j y = ‖y‖ ^ (-2 : ℝ) • y)
    (hQ : ∀ y ∈ V,
      Q y = 1 - (2 * ‖y‖ ^ (-2 : ℝ)) • Matrix.vecMulVec y.ofLp y.ofLp) :
    S.DefMatrix V Q := by
  let m := n.val * n.val
  let x := fstCoord n.val m
  let q := last n.val m
  let F := fun (v y : Point n) ↦ (1 : Mat n) - (2 : ℝ) • Matrix.vecMulVec v.ofLp y.ofLp
  have he (y) (hy : y ∈ V) : Q y = F (j y) y := by
    rw [hQ y hy,hj y hy]
    ext i l
    simp only [F, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, PiLp.smul_apply,
      smul_eq_mul, mul_assoc]
  have ht : Test S (fun z ↦ ∃ v : Point n, (x z ∈ V ∧ v = j (x z)) ∧
      q z = flatten (F v (x z))) := by
    have h := Nat.add_pos_left n.pos m
    have hx := (first n.val m).lift n.val
    have hv := second (n.val + m) n.val
    apply exists_point h n.pos
    apply Test.conj (graph hd (Nat.add_pos_left h _) n.pos hx hv)
    apply Tuple.eq ((second n.val m).lift n.val)
    intro c
    let i := (finProdFinEquiv.symm c).1
    let l := (finProdFinEquiv.symm c).2
    exact (Formula.const ((1 : Mat n) i l)).sub
      ((Formula.const 2).mul ((hv i).mul (hx l)))
  unfold DefMatrix
  apply map_of_test
  apply iff_test ht
  intro z
  constructor
  · rintro ⟨_,⟨hz,rfl⟩,hq⟩
    exact ⟨hz,hq.trans (congrArg flatten (he _ hz).symm)⟩
  · rintro ⟨hz,hq⟩
    exact ⟨_,⟨hz,rfl⟩,hq.trans (congrArg flatten (he _ hz))⟩

#print axioms reflection_def

/-- Lemma 7.4 (lem:exterior-decay). Normalize the identity
on V. The direction has no exceptional zero vector there. -/
theorem direction_def (hV : S.DefSet V) (hv : ∀ y ∈ V, y ≠ 0) :
    S.DefMap V direction := by
  have hi : S.DefMap V id := by
    apply map_of_test
    have hx := first n.val n.val
    exact (hx.mem (Nat.add_pos_left n.pos _) n.pos hV).conj ((second _ _).eq hx S)
  have hu := graph_unit_def (m := n) (q := n) hi
  rw [show {y ∈ V | id y ≠ 0} = V from
    Set.ext fun y ↦ ⟨fun h ↦ h.1,fun h ↦ ⟨h,hv y h⟩⟩] at hu
  unfold DefMap at hu ⊢
  have h : EqOn (fun y ↦ concatenate y (direction y))
      (fun y ↦ concatenate y ((unitMap ∘ id) y)) V := by
    intro y hy
    exact congrArg (concatenate y) (unitMap_of_ne (hv y hy)).symm
  rwa [image_congr h]

#print axioms direction_def

end DefinableGradient.Exterior
