module

public import DefinableGradient.HolderOriginalMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Proposition 9.4 (nri:holderexample), rational coordinates off the origin -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples
open Shear

local notation "rot" => Matrix.toEuclideanLin Shear.J


variable {k : ℕ} {v : Point 3 → Point 2}

/-- Proposition 9.4(i) (nri:holderexample).
The denominator is positive off the origin. -/
theorem power_denominator (w : Point 3) (hw : w ≠ 0) (k : ℕ) :
    0 < w 0 ^ (2 * k) + ((w 1) ^ 2 + (w 2) ^ 2) := by
  rw [Nat.mul_comm 2 k,pow_mul]
  by_cases h₀ : w 0 = 0
  · by_cases h₁ : w 1 = 0
    · have h₂ : w 2 ≠ 0 := by
        intro h
        apply hw
        ext i
        fin_cases i
        · exact h₀
        · exact h₁
        · exact h
      positivity
    · positivity
  · positivity

#print axioms power_denominator

/-- Proposition 9.4(i) (nri:holderexample), eq:power-shear.
The components of the numerator use Jy = (−y₂,y₁). -/
theorem power_components (hv :
    ∀ x y, triple x y ≠ 0 →
      v (triple x y) = (2 * x ^ (2 * k - 1) * (x ^ (2 * k) + ‖y‖ ^ 2)⁻¹) • rot y)
    (w : Point 3) (hw : w ≠ 0) :
    let D := w 0 ^ (2 * k) + ((w 1) ^ 2 + (w 2) ^ 2)
    let N := 2 * w 0 ^ (2 * k - 1)
    v w 0 = (N * D⁻¹) * -w 2 ∧ v w 1 = (N * D⁻¹) * w 1 := by
  obtain ⟨x,y,rfl⟩ := triple_cases w
  intro D N
  rw [hv _ _ hw,sq2]
  change ((2 * x^(2*k-1) * (x^(2*k) + (y 0 ^ 2 + y 1 ^ 2))⁻¹) •
    Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) J y) 0 = _ ∧ _
  simp [D,N,J,triple,Matrix.toEuclideanLin,mulVec,dotProduct,Fin.sum_univ_two]

#print axioms power_components

/-- Proposition 9.4(i) (nri:holderexample).
At each nonzero point the reciprocal denominator and therefore the
entries of the matrix are real analytic on a neighborhood. -/
theorem power_analytic (hv :
    ∀ x y, triple x y ≠ 0 →
      v (triple x y) = (2 * x ^ (2 * k - 1) * (x ^ (2 * k) + ‖y‖ ^ 2)⁻¹) • rot y) :
    AnalyticOnNhd ℝ (B ∘ v) {w | w ≠ 0} := by
  intro w hw
  have hp (i : Fin 3) : AnalyticAt ℝ (fun x : Point 3 ↦ x i) w :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i).analyticAt w
  have hd := (((hp 0).pow (2*k)).add (((hp 1).pow 2).add ((hp 2).pow 2))).inv
    (power_denominator w hw k).ne'
  have hn := (analyticAt_const (v := (2:ℝ))).mul ((hp 0).pow (2*k-1))
  apply analytic_shear
  intro i
  fin_cases i
  · apply ((hn.mul hd).mul (hp 2).neg).congr
    filter_upwards [eventually_ne_nhds (show w ≠ 0 from hw)] with x hx
    exact (power_components hv x hx).1.symm
  · apply ((hn.mul hd).mul (hp 1)).congr
    filter_upwards [eventually_ne_nhds (show w ≠ 0 from hw)] with x hx
    exact (power_components hv x hx).2.symm

#print axioms power_analytic

/-- Proposition 9.4(i) (nri:holderexample), eq:power-shear. The graph
of the intermediate vector is given by two polynomial equations on
the positive denominator branch and two zero equations at the origin. -/
theorem power_vector_graph (hk : 2 ≤ k) (hv0 : v 0 = 0) (hv :
    ∀ x y, triple x y ≠ 0 →
      v (triple x y) = (2 * x ^ (2 * k - 1) * (x ^ (2 * k) + ‖y‖ ^ 2)⁻¹) • rot y)
    (w : Point 3) (u : Point 2) :
    let D := w 0 ^ (2 * k) + ((w 1) ^ 2 + (w 2) ^ 2)
    let N := 2 * w 0 ^ (2 * k - 1)
    ((D = 0 ∧ u 0 = 0 ∧ u 1 = 0) ∨
      (0 < D ∧ D * u 0 + N * w 2 = 0 ∧ D * u 1 - N * w 1 = 0)) ↔ u = v w := by
  intro D N
  have hu (y : Point 2) : (u 0 = y 0 ∧ u 1 = y 1) ↔ u = y := by
    constructor
    · intro h
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    · rintro rfl
      exact ⟨rfl,rfl⟩
  by_cases hw : w = 0
  · have hd : D = 0 := by simp [D,hw,zero_pow (by omega : 2*k ≠ 0)]
    rw [hd,hw,hv0]
    simp only [lt_self_iff_false,false_and,or_false,true_and]
    exact hu 0
  have hd : 0 < D := power_denominator w hw k
  rw [← hu, (power_components hv w hw).1,(power_components hv w hw).2]
  simp only [hd.ne',false_and,false_or,hd,true_and]
  change _ ↔ u 0 = (N * D⁻¹) * -w 2 ∧ u 1 = (N * D⁻¹) * w 1
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor <;> field_simp <;> linarith
  · rintro ⟨h₁,h₂⟩
    rw [h₁,h₂]
    constructor <;> field_simp <;> ring

#print axioms power_vector_graph

end DefinableGradient.Examples
