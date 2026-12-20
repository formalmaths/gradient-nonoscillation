module

public import DefinableGradient.CapSeparateTensor

/-! # Openness and disjointness of the exit tests -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Separation
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar Levels Choice EnergyBands FrameCalc FrameSmooth WithLp Barrier.NoReturn
variable (D : HessianData)
local notation "m₀" => D.C.m + 1
local notation "J₀" => (Set.prod D.O (Ioo (0 : ℝ) D.radius))
local notation "U₀" => (Cap.pair '' J₀)
local notation "G₀" => D.L.gbar
local notation "B₀" => (fun z : Point m₀ × ℝ ↦ D.tensor (Prod.fst z) (Prod.snd z))
local notation "γ₀" => (fun z : Point m₀ × ℝ ↦ deriv (fun r ↦ D.F (Prod.fst z,r)) (Prod.snd z))
local notation "ν₀" => (fun z : Point m₀ × ℝ ↦
  deriv (deriv (fun r ↦ D.F (Prod.fst z,r))) (Prod.snd z))
local notation "μ₀" => (fun z : Point m₀ × ℝ ↦ D.mixed (Prod.fst z) (Prod.snd z))
local notation "E₀" => (fun i : Fin m₀ ↦ (EuclideanSpace.single i (1 : ℝ) : Point m₀))
local notation "Γ₀" => Lift.correction D.L.gbar

/-- Lemma 5.19 (nri:separator, eq:cap-sign-test and nri:rec).
Instantiate every hypothesis of Lemma 5.16 on O, including the
radius, threshold and the explicit formulas for the two norms. -/
theorem sign_data :
    Cap.SignData D.C.S ⟨m₀,Nat.succ_pos _⟩ D.radius D.bound (8 * D.bound)⁻¹
      D.C.polarDomain D.C.polarFamily D.O J₀ G₀ B₀ μ₀ ν₀
      D.tangentNorm D.dualNorm (fun z ↦ D.theta z.1 z.2) D.signSet := by
  have hb := (Square.constants D.toComparisonData).2.2.2.2.2
  have ha := zero_lt_one.trans_le D.lower.1
  have hY : 0 < D.bound := by unfold ComparisonData.bound; positivity
  obtain ⟨hc,hd⟩ := (metric_data D).1
  obtain ⟨hB,dB⟩ := tensor_data D
  have hdot (p q : Point m₀) : ⟪p,q⟫ = p.ofLp ⬝ᵥ q.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]
  refine ⟨D.size.1,hY,by positivity,?_,(polar_tests_original D.C).1,D.base.1,D.base.2.1,rfl,
    hc.continuousOn,hB,continuousMu D,continuousNu D,hd,dB,definableMu D,definableNu D,
    fun y hy ↦ (Comparison.metric_bounds D.C D.L).1 y (D.base.2.2 hy).1,
    symmetric_tensor D,?_,?_,?_,fun _ _ _ _ ↦ rfl⟩
  · rw [← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
    linarith
  · exact fun y _ v ↦ congrArg Real.sqrt (hdot v (toEuclideanLin (G₀ y) v))
  · exact fun y _ v ↦ congrArg Real.sqrt (hdot v (toEuclideanLin (G₀ y)⁻¹ v))
  · exact fun z _ v ↦ congrArg (fun a ↦ a - ν₀ z) (hdot (μ₀ z) v)

/-- Lemma 5.19 (nri:separator, nri:rec).
The two sign fibers are disjoint open sets by Lemma 5.16(i)–(ii). -/
theorem sign_sets {y} (hy : y ∈ D.B) :
    IsOpen (D.signSet (-1) y) ∧ IsOpen (D.signSet 1 y) ∧
    D.signSet 1 y ∩ D.signSet (-1) y = ∅ := by
  obtain ⟨ho,hd,_⟩ := Cap.cap_hessian_original _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (sign_data D)
  have h := (Square.domain D.toComparisonData hy).1
  exact ⟨(ho y h _ (Or.inl rfl)).1,(ho y h _ (Or.inr rfl)).1,hd y h⟩

#print axioms sign_data
#print axioms sign_sets

end DefinableGradient.Bands.Separation
