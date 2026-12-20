module

public import DefinableGradient.HolderOriginalScale
public import DefinableGradient.Formula
public import DefinableGradient.HolderOriginalMatrix
public import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Clearing the common denominator of the escaping shear -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Escape
open Shear
local notation "act" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)

variable {k l : ℕ} {A : Mat 2} {s : ℝ → ℝ} {d : Point 3 → ℝ} {v : Point 3 → Point 2}
    {M : Point 3 → Mat 3}

open MvPolynomial Formula

/-- Proposition 9.6 (prop:metric), eq:escape-shear. The denominator
is polynomial and at least one. Clearing it in the planar field gives
two polynomial numerators. -/
theorem numerators (hv : ∀ x y, d (triple x y) =
    (1 + x ^ 2) * (1 + (1 + x ^ 2) ^ k * ‖y‖ ^ 2) ^ l ∧
    v (triple x y) = ((2 : ℝ) ^ l * x * (d (triple x y))⁻¹) • act A y) :
    (∀ w, 1 ≤ d w) ∧ Term d ∧ Tuple (fun w ↦ d w • v w) := by
  let D : MvPolynomial (Fin 3) ℝ :=
    (1 + X 0 ^ 2) * (1 + (1 + X 0 ^ 2) ^ k * (X 1 ^ 2 + X 2 ^ 2)) ^ l
  have hd (w) : 1 ≤ d w := by
    obtain ⟨x,y,rfl⟩ := triple_cases w
    rw [(hv x y).1]
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
      (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  refine ⟨hd,⟨D,?_⟩,?_⟩
  · intro w
    obtain ⟨x,y,rfl⟩ := triple_cases w
    rw [(hv x y).1,sq2]
    simp [D,triple]
  intro i
  refine ⟨C ((2 : ℝ) ^ l) * X 0 * (C (A i 0) * X 1 + C (A i 1) * X 2),?_⟩
  intro w
  obtain ⟨x,y,rfl⟩ := triple_cases w
  have hn : d (triple x y) ≠ 0 := (zero_lt_one.trans_le (hd _)).ne'
  change _ = (d (triple x y) • v (triple x y)) i
  rw [(hv x y).2,smul_smul,mul_comm (d _),mul_assoc _ (d _)⁻¹,inv_mul_cancel₀ hn,mul_one]
  simp [triple,mulVec,dotProduct,Fin.sum_univ_two]

#print axioms numerators

/-- Proposition 9.6 (prop:metric), it:rational. The planar numerator
determines the first row and column of the cleared metric. -/
theorem rational (hv : ∀ x y, d (triple x y) =
    (1 + x ^ 2) * (1 + (1 + x ^ 2) ^ k * ‖y‖ ^ 2) ^ l ∧
    v (triple x y) = ((2 : ℝ) ^ l * x * (d (triple x y))⁻¹) • act A y) (hm : M = B ∘ v) :
    ∃ P : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ), ∀ w, 1 ≤ d w ∧
      (d w) ^ 2 • M w = P.map (MvPolynomial.eval w.ofLp) := by
  obtain ⟨hd,⟨D,hD⟩,hv'⟩ := numerators hv
  obtain ⟨p,hp⟩ := hv' 0
  obtain ⟨q,hq⟩ := hv' 1
  refine ⟨!![D ^ 2+p ^ 2+q ^ 2, -D*p, -D*q; -D*p, D ^ 2, 0; -D*q, 0, D ^ 2],fun w ↦ ⟨hd w,?_⟩⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hm,B,sq2,hD,hp,hq,Matrix.map_apply] <;> ring

#print axioms rational

/-- Proposition 9.6 (prop:metric), it:analytic. Every polynomial
coordinate is real analytic under evaluation at Euclidean coordinates. -/
theorem polynomial_analytic {p : Point 3 → ℝ} (hp : Term p) :
    AnalyticOnNhd ℝ p univ := by
  obtain ⟨P,hP⟩ := hp
  rw [← show (fun w : Point 3 ↦ MvPolynomial.eval w.ofLp P) = p from funext hP]
  exact AnalyticOnNhd.eval_continuousLinearMap'
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ)) P

#print axioms polynomial_analytic


/-- Proposition 9.6 (prop:metric), it:analytic. Divide each polynomial
entry by d². The same argument with denominator d gives differentiability
of the shear field before taking its partial derivatives. -/
theorem analytic (hv : ∀ x y, d (triple x y) =
    (1 + x ^ 2) * (1 + (1 + x ^ 2) ^ k * ‖y‖ ^ 2) ^ l ∧
    v (triple x y) = ((2 : ℝ) ^ l * x * (d (triple x y))⁻¹) • act A y) (hm : M = B ∘ v) :
    AnalyticOnNhd ℝ M univ ∧ Differentiable ℝ v := by
  obtain ⟨hd,ht,hw⟩ := numerators hv
  obtain ⟨P,hP⟩ := rational hv hm
  have hne (w) := (zero_lt_one.trans_le (hd w)).ne'
  have ha (w) := polynomial_analytic ht w (mem_univ w)
  constructor
  · intro w _
    apply shear_matrix_analytic
    intro i j
    have h : Term (fun t ↦ (d t) ^ 2 * M t i j) := by
      refine ⟨P i j,fun t ↦ ?_⟩
      exact congrArg (fun A : Mat 3 ↦ A i j) (hP t).2.symm
    have hp := (polynomial_analytic h w (mem_univ w)).div ((ha w).pow 2)
      (pow_ne_zero 2 (hne w))
    change AnalyticAt ℝ (fun t ↦ (d t) ^ 2 * M t i j / (d t) ^ 2) w at hp
    simp only [mul_div_cancel_left₀ _ (pow_ne_zero 2 (hne _))] at hp
    exact hp
  intro w
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
  have h : DifferentiableAt ℝ (fun y ↦ (v y).ofLp) w := by
    apply differentiableAt_pi.mpr
    intro i
    have hp := (polynomial_analytic (hw i) w (mem_univ w)).div (ha w) (hne w)
    have he : (fun y ↦ (d y • v y) i / d y) = fun y ↦ v y i := by
      funext y
      simp [mul_div_cancel_left₀ _ (hne y)]
    change AnalyticAt ℝ (fun y ↦ (d y • v y) i / d y) w at hp
    rw [he] at hp
    exact hp.differentiableAt
  exact e.differentiableAt.comp w h

#print axioms analytic

end DefinableGradient.Examples.Escape
