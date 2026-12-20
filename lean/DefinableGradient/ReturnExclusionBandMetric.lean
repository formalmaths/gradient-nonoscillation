module

public import DefinableGradient.ReturnExclusionBandCommon

/-! # The normalized selected derivatives and the metric minimum -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable (D : CapData)
local notation "κ" => D.C.k.val
local notation "μ" => (D.C.m + 1)
local notation "δ" => (κ + (μ + κ))
variable {X : Point (D.C.m + 1) × ℝ → AtlasTriple D}
    {ν : Point D.C.k × ℝ} {F : Point (D.C.m + 1) × ℝ → ℝ} {O : Set (Point (D.C.m + 1))}

/-- Proposition 6.8 (prop:return, eq:return-normalization).
Raise the selected base covector by the inverse metric. -/
def bandV (X : Point μ × ℝ → AtlasTriple D) (z : Point μ × ℝ) :=
  toEuclideanLin (D.L.gbar z.1)⁻¹ (X z).2.1

/-- Proposition 6.8 (prop:return, eq:return-normalization).
Undo the scaling of the transverse covector. -/
def bandP (X : Point μ × ℝ → AtlasTriple D) (z : Point μ × ℝ) :=
  D.L.a z.1 • (X z).2.2

/-- Proposition 6.8 (prop:return, eq:return-normalization).
The two normalizations recover the original triple. -/
theorem normalized {z : Point μ × ℝ} (hz : z.1 ∈ D.C.polarDomain) :
    toEuclideanLin (D.L.gbar z.1) (bandV D X z) = (X z).2.1 ∧
    (D.L.a z.1)⁻¹ • bandP D X z = (X z).2.2 := by
  have hg := ((Comparison.metric_bounds D.C D.L).1 _ hz).2
  have ha := (Comparison.radius_data D.C D.L).2.1 _ hz
  rw [bandV,← Rotation.act_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),
    Rotation.act_one,bandP,inv_smul_smul₀ ha.ne']
  exact ⟨rfl,rfl⟩

/-- Proposition 6.8 (prop:return, eq:return-metric).
The quadratic objective on a level triple agrees with the metric
cost after normalization. -/
theorem normalized_cost {y : Point μ} (hy : y ∈ D.C.polarDomain)
    (z : Point κ) (q : Point μ) (p : Point κ) :
    D.cost y (toEuclideanLin (D.L.gbar y)⁻¹ q) p = cost D y (z,q,(D.L.a y)⁻¹ • p) := by
  have hg := ((Comparison.metric_bounds D.C D.L).1 _ hy).2
  have ha := (Comparison.radius_data D.C D.L).2.1 _ hy
  rw [CapData.cost,← Rotation.act_mul,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),Rotation.act_one]
  unfold cost
  dsimp only
  rw [real_inner_comm,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le,mul_pow,inv_pow,
    _root_.zpow_neg,zpow_ofNat]

/-- Proposition 6.8 (prop:return, eq:return-selected-closure and
eq:return-minimum). The normalized selector belongs to the fixed-level
closure. Its direction lies in the closed cap. Compare with the
triple of every actual realization of the same energy. -/
theorem band_minimum (hν : ν ∈ D.parameters) {z : Point μ × ℝ} (hy : z.1 ∈ D.C.polarDomain)
    {E : ℝ} (h : X z ∈ D.level ν z.1 E ∧ ∀ x ∈ D.level ν z.1 E, cost D z.1 (X z) ≤ cost D z.1 x) :
    (X z).1 ∈ D.capAt ν ∧
    ((X z).1,toEuclideanLin (D.L.gbar z.1) (bandV D X z),(D.L.a z.1)⁻¹ • bandP D X z)
      ∈ D.level ν z.1 E ∧
    ∀ u ∈ D.capAt ν ∩ D.dirs z.1, D.L.f (z.1,u) = E →
      D.cost z.1 (bandV D X z) (bandP D X z) ≤ D.mass z.1 u := by
  obtain ⟨h₁,h₂⟩ := normalized D (X := X) hy
  have hs : D.level ν z.1 E ⊆ Prod.fst ⁻¹' D.capAt ν := by
    apply closure_minimal _ ((Atlas.cap_data D hν).2.1.isClosed.preimage continuous_fst)
    rintro _ ⟨u,hu,rfl⟩
    exact hu.1.1
  rw [h₁,h₂]
  refine ⟨hs h.1,h.1,?_⟩
  intro u hu he
  have hm := h.2 (u,D.L.q (z.1,u),(D.L.a z.1)⁻¹ • D.L.p (z.1,u))
    (subset_closure (mem_image_of_mem _ (show
      u ∈ {x ∈ D.capAt ν ∩ D.dirs z.1 | D.L.f (z.1,x) = E} from ⟨hu,he⟩)))
  rw [bandV,normalized_cost D hy (X z).1,h₂,CapData.mass,CapData.vec,normalized_cost D hy u]
  exact hm

#print axioms bandV
#print axioms bandP
#print axioms normalized
#print axioms normalized_cost
#print axioms band_minimum

end DefinableGradient.Polar.Exclusion
