module

public import DefinableGradient.Observations
public import DefinableGradient.NoReturnScalars
public import DefinableGradient.GraphDirection
public import DefinableGradient.RankBounds
import Mathlib.Tactic.Linarith

/-! # Definability of the normal profile and its directions -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations.Widths
open Blocks

open NormalChart OMinimal Formula Minimum

variable {S : OMinimal} {n k : ℕ+} {m : ℕ} {Ω : Set (Point n)}
    {P : Point n → Point m} {N : Point n → Point k} {d : Point m → ℝ}

/-- Corollary 8.8 (nri:allwidths).
The graph of f is tested by d(P(x)) v = N(x). In dimension zero the
denominator is the constant d(0). The scalar norm h is definable too. -/
theorem profile_def (hΩ : S.DefSet Ω) (hP : S.DefMap Ω P) (hN : S.DefMap Ω N)
    (hd : S.DefScalar (P '' Ω) d) (hp : ∀ w ∈ P '' Ω, 0 < d w) :
    let f := fun x ↦ (d (P x))⁻¹ • N x
    S.DefMap Ω f ∧ S.DefScalar Ω (fun x ↦ ‖f x‖) := by
  intro f
  have hc : S.DefScalar Ω (d ∘ P) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have he : d ∘ P = fun _ ↦ d 0 := by
        funext x
        exact congrArg d (Subsingleton.elim _ _)
      rw [he]
      exact S.defConst (n := n) (m := 1) hΩ (singletonCoord (d 0))
    exact RankAux.compose_def hm hP (F := singletonCoord ∘ d) hd (mapsTo_image _ _)
  have hf : S.DefMap Ω f := by
    let x := fstCoord n.val k.val
    let v := last n.val k.val
    let R := fun (t : Point (n.val + k.val)) (r : ℝ) ↦
      (x t ∈ Ω ∧ r = d (P (x t))) ∧ (x t ∈ Ω ∧ r • v t = N (x t))
    have ht : Test S (fun t ↦ ∃ r, R t r) := by
      apply exists_real (Nat.add_pos_left n.pos _) (P := R)
      have hx := (first n.val k.val).lift 1
      have hr := second (n.val + k.val) 1 0
      have hv := (second n.val k.val).lift 1
      exact (ScalarCounts.value_test (Nat.succ_pos _) hc hx hr).conj
        (Formula.graph hN (Nat.succ_pos _) n.pos hx (fun i ↦ hr.mul (hv i)))
    apply map_of_test
    apply iff_test ht
    intro t
    change (∃ r, R t r) ↔ x t ∈ Ω ∧ v t = (d (P (x t)))⁻¹ • N (x t)
    constructor
    · rintro ⟨r, ⟨hx, rfl⟩, _, he⟩
      exact ⟨hx, (eq_inv_smul_iff₀ (hp _ (mem_image_of_mem P hx)).ne').mpr he⟩
    · rintro ⟨hx, he⟩
      exact ⟨_, ⟨hx, rfl⟩, hx, (eq_inv_smul_iff₀ (hp _ (mem_image_of_mem P hx)).ne').mp he⟩
  exact ⟨hf, Barrier.NoReturn.length_def k.pos hf⟩

/-- Corollary 8.8 (nri:allwidths, part (iv)).
Translate N by y and include the zero value of the normalization at a
zero of N − y, without removing any point of Ω. -/
theorem shifted_def (hN : S.DefMap Ω N) (y : Point k) :
    S.DefMap Ω (fun x ↦ Time.unitMap (N x - y)) := by
  let F := fun x ↦ N x - y
  let x := fstCoord n.val k.val
  let v := last n.val k.val
  have hn := Nat.add_pos_left n.pos k.val
  have hx := first n.val k.val
  have hv := second n.val k.val
  have hf : S.DefMap Ω F := by
    have ht : Tuple (fun t ↦ v t + y) := fun i ↦ (hv i).add (Formula.const (y i))
    apply map_of_test
    apply iff_test (Formula.graph hN hn n.pos hx ht)
    exact fun _ ↦ and_congr_right fun _ ↦ eq_sub_iff_add_eq.symm
  have hz : Tuple (fun _ : Point (n.val + k.val) ↦ (0 : Point k)) := fun _ ↦ Formula.const 0
  apply map_of_test
  apply iff_test ((Formula.graph (graph_unit_def hf) hn n.pos hx hv).disj
    ((Formula.graph hf hn n.pos hx hz).conj (hv.eq hz S)))
  intro t
  change ((x t ∈ Ω ∧ F (x t) ≠ 0) ∧ v t = Time.unitMap (F (x t))) ∨
    ((x t ∈ Ω ∧ 0 = F (x t)) ∧ v t = 0) ↔ x t ∈ Ω ∧ v t = Time.unitMap (F (x t))
  by_cases h : F (x t) = 0
  · simp [h, Time.unitMap]
  · simp [h, Ne.symm h]

#print axioms profile_def
#print axioms shifted_def

end DefinableGradient.Observations.Widths
