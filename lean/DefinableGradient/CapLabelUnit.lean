module

public import DefinableGradient.CapLabelActive

/-! # The unit and angular speed identities -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Atlas
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar ExteriorOrder Levels Levels.Choice WithLp
variable (D : CapData) {ν : Point D.C.k × ℝ}

local notation "κ" => D.C.k.val
local notation "μ" => (D.C.m + 1)
local notation "ρ" => (κ + 1 + (μ + 1))
local notation "δ" => (κ + (μ + κ))

local notation "P₀" => (Subtype.mk (κ + 1) (Nat.succ_pos _) : ℕ+)
local notation "M₀" => (Subtype.mk (μ) (Nat.succ_pos _) : ℕ+)
local notation "B₀" => (Point (κ + 1) × Point μ)
local notation "X₀" => (Point (κ + 1) × Point μ × ℝ)

open Levels.BandCells
variable {W : Set (Point (D.C.k.val + 1) × Point (D.C.m + 1))}
  {t : Point (D.C.k.val + 1)}
  {F : Set (Set (Point (D.C.k.val + 1) × Point (D.C.m + 1)))} {A : Lists D}

open Levels.EnergyBands

variable {y : Point (D.C.m + 1)} {E : ℝ}

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-unit and eq:cap-cells-sign).
The direction (0,1) gives the unit identity. The signs turn the
sum of absolute coordinate derivatives into the derivative of u. -/
theorem unit (h : Listed D W A) (ht : readPair t ∈ D.parameters) (i : Fin A.j)
    {B : Set (Point μ × ℝ)} (ho : IsOpen B) (hd : D.C.S.DefSet (Cap.pair '' B))
    (hm : ∀ z ∈ B, (readPair t, z) ∈ D.attained)
    (hf : ContDiffOn ℝ 2 (fun z ↦ selector D (readPair t, z)) B)
    (hs : strip D W A i t ⊆ B) {u : Point ρ → ℝ}
    (hu : EqOn u (increment D A i) (region D W A i)) (hz : (y, E) ∈ strip D W A i t) :
    let σ := fun r ↦ (selector D (readPair t, y, r)).1
    let g := fun r ↦ u (external (t, y, r))
    D.L.a y * ⟪(selector D (readPair t, y, E)).2.2, deriv σ E⟫ = 1 ∧
    ⟪A.ε i, deriv σ E⟫ = ∑ j, |deriv σ E j| ∧
    0 < ‖deriv σ E‖ ∧ ‖deriv σ E‖ ≤ deriv g E := by
  intro σ g
  have hh := level_differential D ht ho hd hm hf (hs hz) 0 1
  have hunit : D.L.a y * ⟪(selector D (readPair t, y, E)).2.2, deriv σ E⟫ = 1 := by
    simpa only [map_zero,one_smul,zero_add,inner_zero_right] using hh.symm
  have hp : 0 < ‖deriv σ E‖ := by
    apply norm_pos_iff.mpr
    intro he
    rw [he,inner_zero_right,mul_zero] at hunit
    exact zero_ne_one hunit
  have hσ : DifferentiableAt ℝ σ E :=
    ((hf.fst.contDiffAt (ho.mem_nhds (hs hz))).differentiableAt (by norm_num)).comp E
      (differentiableAt_const _ |>.prodMk differentiableAt_id)
  have hsign := (((h.2.2.2.2.2.2.2.2 t ht).2.2.2.2.2.2.2 i).2.2.2 y hz.1).1 E hz.2
  have hsign' : ⟪A.ε i, deriv σ E⟫ = ∑ j, |deriv σ E j| := by
    simpa only [Unary.deriv_coords _ hσ,σ] using hsign
  have he : g =ᶠ[𝓝 E] fun r ↦ ⟪A.ε i, σ r - A.low (t, y) i⟫ := by
    filter_upwards [isOpen_Ioo.mem_nhds hz.2] with r hr
    change u (external (t, y, r)) = _
    rw [hu ((section_region D h i t (y, r)).mpr ⟨hz.1,hr⟩),increment,
      (slice_location D t (y, r)).1,(slice_location D t (y, r)).2]
  have hder := ((innerSL ℝ (A.ε i)).hasFDerivAt.comp_hasDerivAt E
    (hσ.hasDerivAt.sub_const (A.low (t, y) i))).deriv
  refine ⟨hunit,hsign',hp,?_⟩
  rw [he.deriv_eq]
  exact (Cluster.norm_le_abs_sum _).trans_eq (hsign'.symm.trans hder.symm)

#print axioms unit

end DefinableGradient.Bands.Atlas
