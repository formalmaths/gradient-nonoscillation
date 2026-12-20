module

public import DefinableGradient.EscapeOriginalPartials
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # The escaping orbit and the logarithmic angular parameter -/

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

/-- Proposition 9.6 (prop:metric), eq:escape-orbit. The derivative of
the logarithmic angular parameter. -/
theorem angular (hs : ∀ x, s x = Real.sqrt (1 + x ^ 2)) (t : ℝ) :
    HasDerivAt (fun r ↦ Real.log (s r)) (t * (1 + t ^ 2)⁻¹) t := by
  obtain ⟨h,h1,_,hd⟩ := root_scale hs t
  have hp := zero_lt_one.trans_le h1
  convert hd.log hp.ne' using 1
  rw [← h]
  field_simp

#print axioms angular

/-- Proposition 9.6 (prop:metric), eq:escape-orbit. Differentiate
the product of the circular map with the decaying amplitude and
evaluate the field on the orbit. -/
theorem orbit (hs : ∀ x, s x = Real.sqrt (1 + x ^ 2)) (hk : 0 < k)
    (ha : A = J - (k : ℝ) • (1 : Mat 2)) (hv : ∀ x y, d (triple x y) =
    (1 + x ^ 2) * (1 + (1 + x ^ 2) ^ k * ‖y‖ ^ 2) ^ l ∧
    v (triple x y) = ((2 : ℝ) ^ l * x * (d (triple x y))⁻¹) • act A y)
    (ht : ∀ t ∈ Ioi (1 : ℝ),
      c t = (s t ^ k)⁻¹ • E (Real.log (s t)) ∧ θ t = triple t (c t))
    {t : ℝ} (ht' : t ∈ Ioi (1 : ℝ)) :
    ‖c t‖ = (s t ^ k)⁻¹ ∧
      HasDerivAt c ((t * (1 + t ^ 2)⁻¹) • act A (c t)) t ∧
      (t * (1 + t ^ 2)⁻¹) • act A (c t) = v (θ t) ∧
      HasDerivAt θ (triple 1 (v (θ t))) t := by
  obtain ⟨hc,hθ⟩ := ht t ht'
  obtain ⟨h,h1,_,_⟩ := root_scale hs t
  have hp := zero_lt_one.trans_le h1
  obtain ⟨hn,he⟩ := shear_circle (Real.log (s t))
  have hnorm : ‖c t‖ = (s t ^ k)⁻¹ := by
    rw [hc,norm_smul,hn,mul_one,Real.norm_of_nonneg (by positivity)]
  have hder : HasDerivAt c ((t * (1+t ^ 2)⁻¹) • act A (c t)) t := by
    have hE : HasDerivAt (fun r ↦ E (Real.log (s r)))
        ((t * (1+t ^ 2)⁻¹) • act J (E (Real.log (s t)))) t :=
      by simpa using! he.scomp t (angular hs t)
    have hprod := (inverse_power_deriv hs hk t).smul hE
    have hlin (y : Point 2) : act A y = act J y - (k : ℝ) • y := by
      rw [ha,map_sub,map_smul]
      change _ - (k : ℝ) • act 1 y = _
      simp
    have hcalc : (t * (1+t ^ 2)⁻¹) • act A (c t) =
        (s t ^ k)⁻¹ • (t * (1+t ^ 2)⁻¹) • act J (E (Real.log (s t))) +
        (-(k : ℝ) * t * (s t ^ 2)⁻¹ * (s t ^ k)⁻¹) • E (Real.log (s t)) := by
      rw [hlin,hc,map_smul,h]
      module
    rw [hcalc]
    apply hprod.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds ht'] with r hr
    exact (ht _ hr).1
  have hv' : (t * (1+t ^ 2)⁻¹) • act A (c t) = v (θ t) := by
    have heq : (1+t ^ 2) ^ k * ‖c t‖ ^ 2 = 1 := by
      rw [hnorm,← h,inv_pow,← pow_mul,← pow_mul,Nat.mul_comm 2,
        mul_inv_cancel₀ (by positivity)]
    rw [hθ,(hv _ _).2,(hv _ _).1,heq,one_add_one_eq_two]
    congr 1
    field_simp
  refine ⟨hnorm,hder,hv',?_⟩
  rw [← hv']
  apply (triple_deriv (hasDerivAt_id' t) hder).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds ht'] with r hr
  exact (ht _ hr).2

#print axioms orbit

/-- Proposition 9.6 (prop:metric), eq:escape-orbit. The orbit is C¹
on its prescribed open interval, with derivative (1,v(θ(t))). -/
theorem orbit_smooth (hd : Differentiable ℝ v)
    (hv : ∀ t ∈ Ioi (1 : ℝ), HasDerivAt θ (triple 1 (v (θ t))) t) :
    ContDiffOn ℝ 1 θ (Ioi 1) := by
  have hc : ContinuousOn θ (Ioi 1) := fun t ht ↦ (hv t ht).continuousAt.continuousWithinAt
  have htr : Continuous (fun y ↦ triple 1 y) := by
    apply ContDiff.continuous (𝕜 := ℝ) (n := 1)
    apply contDiff_euclidean.mpr
    intro i
    fin_cases i
    · exact contDiff_const
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  refine (contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).mpr
    ⟨fun r hr ↦ (hv _ hr).differentiableAt.differentiableWithinAt,?_⟩
  exact ((htr.comp hd.continuous).comp_continuousOn hc).congr
    (fun u hu ↦ (hv u hu).hasDerivWithinAt.derivWithin (isOpen_Ioi.uniqueDiffOn _ hu))

#print axioms orbit_smooth

end DefinableGradient.Examples.Escape
