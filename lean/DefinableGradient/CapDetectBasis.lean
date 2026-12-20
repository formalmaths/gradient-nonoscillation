module

public import DefinableGradient.CapDetectKoszul

/-! # Coordinate entries of the covariant Hessian -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Detection
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar WithLp InnerProductSpace
variable (D : HessianData) {y : Point (D.C.m + 1)} {s : ℝ} {j : Fin (D.C.m + 1)}
local notation "m₀" => D.C.m + 1
local notation "G₀" => D.L.gbar y
local notation "g₀" => toEuclideanLin (D.L.gbar y)
local notation "t₀" => D.L.a y
local notation "γ₀" => deriv (fun r ↦ D.F (y,r)) s
local notation "ζ₀" => D.φ j y s
local notation "w₀" => D.trial y s
local notation "e₀" => (EuclideanSpace.single (Fin.last D.C.m) (1 : ℝ) : Point m₀)
local notation "H₀" => toEuclideanLin (D.R y)ᵀ (EuclideanSpace.single j 1)
local notation "u₀" => toEuclideanLin G₀⁻¹ (toEuclideanLin (D.R y)ᵀ (EuclideanSpace.single j 1))
local notation "v₀" => (D.φ j y s)⁻¹ • (toEuclideanLin G₀⁻¹
  (toEuclideanLin (D.R y)ᵀ (EuclideanSpace.single j 1)))
local notation "d₀" => fderiv ℝ (fun x ↦ D.F (x,s)) y e₀
local notation "Hj" => Lift.row D.R j y
local notation "∇H" => dualRow D.L.gbar D.R j y
local notation "Γ₀" => Lift.correction D.L.gbar y
local notation "F₀" => (fun x ↦ D.F (x,s))
local notation "h₀" => hessian D.L.gbar (fun x ↦ D.F (x,s)) y
local notation "dg" => fderiv ℝ D.L.gbar y

/-- Lemma 5.18 (nri:detect, eq:cap-row-differentiation).
A linear scalar identity can be tested on the coordinate basis. -/
theorem basis_zero {n : ℕ} (f : Point n → ℝ)
    (ha : ∀ x y, f (x + y) = f x + f y) (hs : ∀ (a : ℝ) x, f (a • x) = a * f x)
    (he : ∀ i, f (EuclideanSpace.single i 1) = 0) (z : Point n) : f z = 0 := by
  let L : Point n →ₗ[ℝ] ℝ := ⟨⟨f,ha⟩,hs⟩
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have h (i) : L (e i) = 0 := by rw [EuclideanSpace.basisFun_apply]; exact he i
  change L z = 0
  rw [← e.sum_repr z,map_sum]
  simp only [map_smul,h,smul_zero,Finset.sum_const_zero]

/-- Lemma 5.18 (nri:detect, eq:cap-row-differentiation).
The base slice is C² at every point of the cylinder. -/
theorem slice_smooth (hy : y ∈ D.O) (hs : s ∈ Ioo 0 D.radius) :
    ContDiffAt ℝ 2 F₀ y :=
  (D.regular.1.contDiffAt ((D.base.2.1.prod isOpen_Ioo).mem_nhds
    (show (y,s) ∈ D.O ×ˢ Ioo 0 D.radius from ⟨hy,hs⟩))).comp y
      (contDiffAt_id.prodMk contDiffAt_const)

/-- Lemma 5.18 (nri:detect, eq:cap-row-differentiation).
Read off a coordinate of the covariant Hessian in Setting 5.17. -/
theorem entry (hy : y ∈ D.O) (hs : s ∈ Ioo 0 D.radius) (i k : Fin m₀) :
    let a : Point m₀ := EuclideanSpace.single i 1
    let b : Point m₀ := EuclideanSpace.single k 1
    ⟪a,toEuclideanLin h₀ b⟫ = fderiv ℝ (fderiv ℝ F₀) y a b - fderiv ℝ F₀ y (Γ₀ a b) := by
  intro a b
  have h : ⟪a,toEuclideanLin h₀ b⟫ = h₀ i k := by
    rw [show a = EuclideanSpace.single i (1:ℝ) from rfl,EuclideanSpace.inner_single_left]
    simp [b,EuclideanSpace.single,Matrix.mulVec,dotProduct]
  have hd := ((slice_smooth D hy hs).fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero
  have he := hd.hasFDerivAt.clm_apply (hasFDerivAt_const b y)
  simp only [ContinuousLinearMap.comp_zero,zero_add] at he
  rw [h]
  change fderiv ℝ (fun z ↦ fderiv ℝ F₀ z b) y a - _ = _
  rw [he.fderiv]
  rfl

#print axioms basis_zero
#print axioms slice_smooth
#print axioms entry

end DefinableGradient.Bands.Detection
