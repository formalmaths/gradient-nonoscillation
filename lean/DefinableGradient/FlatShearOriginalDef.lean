module

public import DefinableGradient.FlatShearOriginalScale
public import DefinableGradient.ScalarVelocity
public import DefinableGradient.FrameTest
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Proposition 9.5 (prop:flat-shear), defining the shear and the metric from exp -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Flat
open Shear

local notation "rot" => Matrix.toEuclideanLin Shear.J

variable {ρ : ℝ → ℝ} {v : Point 3 → Point 2} {x α : ℝ}
open Formula Minimum NormalChart OMinimal
variable {𝓢 : OMinimal}

/-- Proposition 9.5 (prop:flat-shear, part (i)).
Use two auxiliary real coordinates, first the exponent and then ρ.
Clearing denominators recovers exactly the nonzero branch of v. -/
theorem shear_graph (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2))
    (hv0 : ∀ y, v (triple 0 y) = 0)
    (hv : ∀ x y, x ≠ 0 → v (triple x y) =
      (2 * x⁻¹ * (ρ x) ^ 2 * ((ρ x) ^ 2 + ‖y‖ ^ 2)⁻¹) • rot y)
    (w : Point 3) (u : Point 2) :
    ((w 0 = 0 ∧ u = 0) ∨ ∃ z : Point 2, 2 * (w 0)^2 * z 0 = -1 ∧
      z 1 = Real.exp (z 0) ∧
      (w 0 * ((z 1)^2 + ‖last 1 2 w‖^2)) • u =
        (2 * (z 1)^2) • rot (last 1 2 w)) ↔ u = v w := by
  obtain ⟨x, y, rfl⟩ := triple_cases w
  have hy : last 1 2 (triple x y) = y := by ext i; fin_cases i <;> rfl
  rw [hy]
  change ((x = 0 ∧ u = 0) ∨ ∃ z : Point 2, 2 * x^2 * z 0 = -1 ∧
      z 1 = Real.exp (z 0) ∧
      (x * ((z 1)^2 + ‖y‖^2)) • u = (2 * (z 1)^2) • rot y) ↔ _
  by_cases hx : x = 0
  · simp [hx, hv0]
  have hr : 0 < ρ x := by rw [hρ _ hx]; exact Real.exp_pos _
  have hd : 0 < (ρ x)^2 + ‖y‖^2 := by positivity
  have he : (x * ((ρ x)^2 + ‖y‖^2)) • u = (2 * (ρ x)^2) • rot y ↔ u = v (triple x y) := by
    rw [hv _ _ hx, ← eq_inv_smul_iff₀ (mul_ne_zero hx hd.ne'), smul_smul]
    have hm : (x * ((ρ x)^2 + ‖y‖^2))⁻¹ * (2 * (ρ x)^2) =
        2 * x⁻¹ * (ρ x)^2 * ((ρ x)^2 + ‖y‖^2)⁻¹ := by field_simp
    rw [hm]
  constructor
  · rintro (⟨h, _⟩ | ⟨z, h₁, h₂, h₃⟩)
    · exact (hx h).elim
    have h : z 0 = -(x^2)⁻¹ / 2 := by field_simp; linarith
    rw [h, ← hρ _ hx] at h₂
    rw [h₂] at h₃
    exact he.mp h₃
  · intro hu
    refine Or.inr ⟨pair (-(x^2)⁻¹ / 2) (ρ x), ?_, hρ _ hx, he.mpr hu⟩
    change 2 * x^2 * (-(x^2)⁻¹ / 2) = -1
    field_simp

/-- Proposition 9.5 (prop:flat-shear, part (i)).
Each test in the two branches is polynomial or uses the given graph of exp. -/
theorem shear_def (hexp : 𝓢.DefScalar (n := 1) univ (fun w ↦ Real.exp (w 0)))
    (hρ : ∀ x, x ≠ 0 → ρ x = Real.exp (-(x ^ 2)⁻¹ / 2))
    (hv0 : ∀ y, v (triple 0 y) = 0)
    (hv : ∀ x y, x ≠ 0 → v (triple x y) =
      (2 * x⁻¹ * (ρ x) ^ 2 * ((ρ x) ^ 2 + ‖y‖ ^ 2)⁻¹) • rot y) :
    𝓢.DefMap univ v := by
  have hw := first 3 2
  have hu := second 3 2
  have hz : Tuple (fun _ : Point 5 ↦ (0 : Point 2)) := fun _ ↦ Formula.const 0
  have test : Test 𝓢 (fun t : Point 5 ↦ ∃ z : Point 2,
      2 * (fstCoord 3 2 t 0)^2 * z 0 = -1 ∧ z 1 = Real.exp (z 0) ∧
      (fstCoord 3 2 t 0 * ((z 1)^2 + ‖last 1 2 (fstCoord 3 2 t)‖^2)) • last 3 2 t =
        (2 * (z 1)^2) • rot (last 1 2 (fstCoord 3 2 t))) := by
    apply exists_point (by decide : 0 < 5) (by decide : 0 < 2)
    have hX := (hw 0).lift 2
    have hY : Tuple (fun t ↦ last 1 2 (fstCoord 3 2 (fstCoord 5 2 t))) :=
      fun i ↦ (hw (i.natAdd 1)).lift 2
    have hJ : Tuple (fun _ : Point 7 ↦ flatten J) := fun i ↦ Formula.const _
    have hR := action_terms (a := 2) (b := 2) hJ hY
    simp only [unflat_flatten] at hR
    have hZ := second 5 2
    have hA := hX.mul ((hZ 1).sq.add hY.sq)
    have hB := (Formula.const 2).mul (hZ 1).sq
    have h₁ := (((Formula.const 2).mul hX.sq).mul (hZ 0)).eq (Formula.const (-1)) 𝓢
    have h₂ := ScalarCounts.value_test (by decide : 0 < 7) hexp (hZ 0).single (hZ 1)
    refine h₁.conj (Test.conj ?_ ?_)
    · exact iff_test h₂ (fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩)
    · apply Tuple.eq _ _ 𝓢
      · exact fun i ↦ hA.mul ((hu i).lift 2)
      · exact fun i ↦ hB.mul (hR i)
  apply map_of_test
  apply iff_test ((((hw 0).eq (Formula.const 0) 𝓢).conj (hu.eq hz 𝓢)).disj test)
  intro t
  exact (shear_graph hρ hv0 hv _ _).trans
    ⟨fun h ↦ ⟨mem_univ _, h⟩, fun h ↦ h.2⟩

/-- Proposition 9.5 (prop:flat-shear, part (i)).
The polynomial matrix B composed with the shear is definable. -/
theorem metric_def (hv : 𝓢.DefMap univ v) : 𝓢.DefMatrix univ (B ∘ v) := by
  have ht : Test 𝓢 (fun t : Point (3 + 9) ↦ ∃ u : Point 2,
      (fstCoord 3 9 t ∈ univ ∧ u = v (fstCoord 3 9 t)) ∧ last 3 9 t = flatten (B u)) := by
    apply exists_point (by decide : 0 < 3 + 9) (by decide : 0 < 2)
    have hu := second (3 + 9) 2
    have he (i j : Fin 3) : Term (fun t ↦ B (last (3 + 9) 2 t) i j) := by
      have hn (l) := (Formula.const 0).sub (hu l)
      simp only [zero_sub] at hn
      fin_cases i <;> fin_cases j
      · exact (Formula.const 1).add hu.sq
      · exact hn 0
      · exact hn 1
      · exact hn 0
      · exact Formula.const 1
      · exact Formula.const 0
      · exact hn 1
      · exact Formula.const 0
      · exact Formula.const 1
    exact (Formula.graph hv (by decide) (by decide) ((first 3 9).lift 2) hu).conj
      (((second 3 9).lift 2).eq (fun i ↦
        he (finProdFinEquiv.symm (show Fin (3*3) from i) : Fin 3 × Fin 3).1
        (finProdFinEquiv.symm (show Fin (3*3) from i) : Fin 3 × Fin 3).2) 𝓢)
  apply map_of_test
  apply iff_test ht
  intro t
  constructor
  · rintro ⟨u, ⟨hw, rfl⟩, he⟩
    exact ⟨hw, he⟩
  · exact fun h ↦ ⟨_, ⟨h.1, rfl⟩, h.2⟩

#print axioms shear_graph
#print axioms shear_def
#print axioms metric_def

end DefinableGradient.Examples.Flat
