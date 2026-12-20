module

public import DefinableGradient.ReturnExclusionHessTensor
public import DefinableGradient.CapHessOriginal

/-! # The sign data for selecting the positive boundaries -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion.Hess
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Bands Bands.Separation Polar Levels Choice EnergyBands
open FrameCalc FrameSmooth WithLp Barrier.NoReturn
variable (D : Band)
local notation "m₀" => D.C.m + 1
local notation "J₀" => (Set.prod D.O (Ioo (0 : ℝ) D.radius))
local notation "U₀" => (Cap.pair '' J₀)
local notation "G₀" => D.L.gbar
local notation "B₀" => (fun z : Point m₀ × ℝ ↦ tensor D (Prod.fst z) (Prod.snd z))
local notation "γ₀" => (fun z : Point m₀ × ℝ ↦ deriv (fun r ↦ D.F (Prod.fst z, r)) (Prod.snd z))
local notation "ν₀" => (fun z : Point m₀ × ℝ ↦
  deriv (deriv (fun r ↦ D.F (Prod.fst z, r))) (Prod.snd z))
local notation "μ₀" => (fun z : Point m₀ × ℝ ↦ mixed D (Prod.fst z) (Prod.snd z))
local notation "E₀" => (fun i : Fin m₀ ↦ (EuclideanSpace.single i (1 : ℝ) : Point m₀))
local notation "Γ₀" => Lift.correction D.L.gbar

/-- Proposition 6.8 (prop:return, eq:return-positive).
Instantiate every hypothesis of Lemma 5.16 on O, including the
radius, threshold and the explicit formulas for the two norms. -/
theorem sign_data {Y : ℝ} (hY : 0 < Y) :
    Cap.SignData D.C.S ⟨m₀, Nat.succ_pos _⟩ D.radius Y (8 * Y)⁻¹
      D.C.polarDomain D.C.polarFamily D.O J₀ G₀ B₀ μ₀ ν₀
      (tangentNorm D) (dualNorm D) (fun z ↦ theta D z.1 z.2) (signSet D Y) := by
  obtain ⟨hc, hd⟩ := (metric_data D).1
  obtain ⟨hB, dB⟩ := tensor_data D
  have hdot (p q : Point m₀) : ⟪p, q⟫ = p.ofLp ⬝ᵥ q.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  refine ⟨D.size.1, hY, by positivity, ?_, (polar_tests_original D.C).1, D.base.1, D.base.2.1, rfl,
    hc.continuousOn, hB, continuousMu D, continuousNu D, hd, dB, definableMu D, definableNu D,
    fun y hy ↦ (Comparison.metric_bounds D.C D.L).1 y (D.base.2.2 hy).1,
    symmetric_tensor D, ?_, ?_, ?_, fun _ _ _ _ ↦ rfl⟩
  · rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    linarith
  · exact fun y _ v ↦ congrArg Real.sqrt (hdot v (toEuclideanLin (G₀ y) v))
  · exact fun y _ v ↦ congrArg Real.sqrt (hdot v (toEuclideanLin (G₀ y)⁻¹ v))
  · exact fun z _ v ↦ congrArg (fun a ↦ a - ν₀ z) (hdot (μ₀ z) v)


#print axioms sign_data

/-- Proposition 6.8 (prop:return, eq:return-positive). At the positive
sign the strict test has no absolute value in its right hand side. -/
theorem positive (Y : ℝ) (y : Point m₀) :
    signSet D Y 1 y =
      {s ∈ Ioo 0 D.radius | ∃ v, tangentNorm D y v < Y ∧ 0 < theta D y s v ∧
        dualNorm D y (Cap.residual (tensor D y s) (mixed D y s) v) <
          (8 * Y)⁻¹ * theta D y s v} := by
  ext s
  simp only [signSet, mem_ofPred_eq, one_mul]
  apply and_congr_right
  intro _
  apply exists_congr
  intro v
  apply and_congr_right
  intro _
  apply and_congr_right
  intro ht
  rw [abs_of_pos ht]

#print axioms positive

end DefinableGradient.Polar.Exclusion.Hess
