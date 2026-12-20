module

public import DefinableGradient.ReturnExclusionCounts
public import DefinableGradient.ReturnExclusionWorkRow

/-! # The inverse-label formula for each comparison row -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

namespace Regular

variable (D : CapData) {S : AtlasInput D → ℝ}
local notation "ℓ" => (D.C.m + 1)
variable {ν : Point D.C.k × ℝ} {ξ : Point D.C.m} {h s v : ℝ}
    {R : Point (D.C.m + 1) → Mat (D.C.m + 1)} {E : Mat (D.C.m + 1)}
    {F : Point (D.C.m + 1) × ℝ → ℝ} {O : Set (Point (D.C.m + 1))}
local notation "Z₀" => (Set.ofPred (fun p ↦ (ν, p) ∈ D.attained))
local notation "S₀" => (fun p ↦ S (ν, p))
local notation "𝕍" => (Icc (3 / 5 : ℝ) (9 / 10))

/-- Proposition 6.8 (prop:return, eq:return-row-identities).
Read a row of the lifted matrix EP as the covector given by the
same row of E evaluated after P. -/
theorem row_apply {m : ℕ} (A B : Mat m) (i : Fin m) (x : Point m) :
    toEuclideanLin (A * B) x i = ⟪WithLp.toLp 2 (A i), toEuclideanLin B x⟫ := by
  rw [Rotation.act_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

/-- Proposition 6.8 (prop:return, eq:return-row-identities).
Use the inverse-gradient formula at an attained band point and
evaluate the lifted row, retaining both parameter identities. -/
theorem identities (i : Fin ℓ) (ho : IsOpen O)
    (hc : ContDiffOn ℝ 2 F (O ×ˢ Ioo 0 ν.2))
    (hm : ∀ y ∈ O, ∀ s ∈ Ioo 0 ν.2, (ν, y, F (y, s)) ∈ D.attained)
    (hi : ∀ y ∈ O, ∀ s ∈ Ioo 0 ν.2, 0 < deriv (fun t ↦ F (y, t)) s ∧
      S (ν, y, F (y, s)) = s)
    (hv : 0 < v) (hy : Lift.pair ξ (v * h) ∈ O) (hs : s ∈ Ioo 0 ν.2)
    (hr : R (Lift.pair ξ (v * h)) = E * rowProject (Lift.pair ξ (v * h))) :
    let y := Lift.pair ξ (v * h)
    let e := F (y, s)
    (v, e) ∈ rowDomain D S ν h ξ ∧ S (ν, y, e) = s ∧
      rowValue D S ν h ξ (WithLp.toLp 2 (E i)) (v, e) =
        workRow D.L.a D.L.gbar R F i y s := by
  intro y e
  have hinv := inverse_gradient (Z := Z₀) (S := S₀) ho hc hm hi hy hs rfl
  obtain ⟨he, hg⟩ := inverse_gradient_vector (Z := Z₀) (S := S₀) ho hc hm hi hy hs rfl
  refine ⟨⟨hv, hinv.1⟩, he, ?_⟩
  have ha : D.L.a y = v * h := (D.L.radius _ (hm y hy _ hs).2.1).trans
    (Lift.Annulus.projections ξ (v * h)).2
  change -(v * h) * ⟪WithLp.toLp 2 (E i), toEuclideanLin (rowProject y)
    (toEuclideanLin (D.L.gbar y)⁻¹ (gradient (fun x ↦ S (ν, x, e)) y))⟫ = _
  change R y = E * rowProject y at hr
  unfold workRow Lift.row
  rw [ha, hr, row_apply, hg, map_smul, map_smul, real_inner_smul_right]
  ring

#print axioms row_apply
#print axioms identities

end DefinableGradient.Polar.Exclusion.Regular
