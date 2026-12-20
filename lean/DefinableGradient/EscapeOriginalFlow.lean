module

public import DefinableGradient.EscapeOriginalOrbit
public import DefinableGradient.HolderOriginalGradient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # The physical flow and gradients of both potentials -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Escape
open Shear
local notation "act" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)

variable {k l : ℕ} {A : Mat 2} {s : ℝ → ℝ} {d : Point 3 → ℝ} {v : Point 3 → Point 2}
    {M : Point 3 → Mat 3}
variable {c : ℝ → Point 2} {θ : ℝ → Point 3} {F G : Point 3 → ℝ}

/-- Proposition 9.6 (prop:metric), it:flow. Differentiate the negative
first coordinate in the Euclidean product. -/
theorem gradient_first (hf : ∀ x y, F (triple x y) = -x) (w : Point 3) :
    gradient F w = triple (-1) 0 := by
  let L := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
  have he : F = fun v ↦ -L v := by
    funext v
    obtain ⟨x,y,rfl⟩ := triple_cases v
    exact hf x y
  apply HasGradientAt.gradient
  rw [he,hasGradientAt_iff_hasFDerivAt]
  convert (L.hasFDerivAt (x := w)).neg using 1
  apply ContinuousLinearMap.ext
  intro u
  rw [InnerProductSpace.toDual_apply_apply]
  simp [L,triple,PiLp.inner_apply,Fin.sum_univ_three]

#print axioms gradient_first

/-- Proposition 9.6 (prop:metric), it:flow and it:escape. Apply the
explicit shear inverse of Lemma 9.3 to the first coordinate gradient.
The first coordinate alone gives escape. -/
theorem physical (hf : ∀ x y, F (triple x y) = -x) (hm : M = B ∘ v)
    (ht : ∀ t ∈ Ioi (1 : ℝ), θ t = triple t (c t))
    (hd : ∀ t ∈ Ioi (1 : ℝ), HasDerivAt θ (triple 1 (v (θ t))) t) :
    (∀ t ∈ Ioi (1 : ℝ), HasDerivAt θ (-metricGradient M F (θ t)) t) ∧
    Tendsto (fun t ↦ ‖θ t‖) atTop atTop := by
  constructor
  · intro t h
    rw [metricGradient,gradient_first hf,hm,Function.comp_apply,
      shear_inverse_orthogonal _ _ _ (inner_zero_left _),neg_one_smul,zero_add]
    have he : -triple (-1) (-(v (θ t))) = triple 1 (v (θ t)) := by
      ext i
      fin_cases i <;> simp [triple]
    rw [he]
    exact hd _ h
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop b] with t h ht'
  rw [ht _ h]
  exact (ht'.trans (le_abs_self t)).trans (triple_bounds _ _).1

#print axioms physical

/-- Proposition 9.6 (prop:metric), eq:escape-reparam. The gradient
of G is the gradient of F multiplied by the reciprocal clock derivative. -/
theorem gradient_reparam (hf : ∀ x y, F (triple x y) = -x)
    (hg : ∀ x y, G (triple x y) = (1 + x ^ 2)⁻¹)
    {t : ℝ} (ht : 0 < t) (y : Point 2) :
    gradient G (triple t y) =
      ((2*t)⁻¹ * (1+t ^ 2) ^ 2)⁻¹ • gradient F (triple t y) := by
  let L := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
  have he : G = fun v ↦ (1 + (L v) ^ 2)⁻¹ := by
    funext w
    obtain ⟨x,y,rfl⟩ := triple_cases w
    exact hg x y
  have hfun : HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) (- (2*t) / (1+t ^ 2) ^ 2) t := by
    simpa using! ((hasDerivAt_pow 2 t).const_add (1 : ℝ)).inv (by positivity)
  have hd := hfun.comp_hasFDerivAt (triple t y) L.hasFDerivAt
  rw [gradient_first hf]
  apply HasGradientAt.gradient
  rw [he,hasGradientAt_iff_hasFDerivAt]
  convert hd using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro u
  rw [InnerProductSpace.toDual_apply_apply,real_inner_smul_left]
  simp [L,triple,PiLp.inner_apply,Fin.sum_univ_three,smul_apply]
  field_simp

#print axioms gradient_reparam

end DefinableGradient.Examples.Escape
