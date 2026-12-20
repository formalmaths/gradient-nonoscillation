module

public import DefinableGradient.CapTraceData

/-! # Regularity of the compactified cap data -/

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

variable {u v : Point (D.C.k.val + 1 + (D.C.m + 1 + 1)) → ℝ}
variable {s : ℝ} {V : Set (Point (D.C.m + 1))}
    {e : Point (D.C.m + 1) × ℝ → ℝ} {θ : Point (D.C.m + 1) × ℝ → Point D.C.k}

local notation "N₀" => (1 + δ)
variable {H : Set (Point (D.C.m + 1) × ℝ)}

/-- Lemma 5.4(vii) (lem:cap-atlas, eq:cap-extension-data). Invert the
positive metric, act on the selected covector and compactify. All
operations are C² on the stated domain. -/
theorem packet_smooth (hm : ∀ z ∈ H, (ν, z.1, e z) ∈ D.attained)
    (he : ContDiffOn ℝ 2 e H)
    (hf : ContDiffOn ℝ 2 (fun z ↦ selector D (ν, z.1, e z)) H) :
    ContDiffOn ℝ 2 (packet D ν e) H := by
  have hs : MapsTo Prod.fst H D.C.polarDomain := fun _ hz ↦ (hm _ hz).2.1
  have hG := Comparison.metric_smooth D.C D.L
  have hi : ContDiffOn ℝ 2 (fun z ↦ (D.L.gbar z.1)⁻¹) H :=
    ((contDiffOn_infty.mp (inverse_matrix_smooth μ) 2).comp hG
      (fun y hy ↦ ((Comparison.metric_bounds D.C D.L).1 y hy).2)).comp contDiffOn_fst hs
  have ha := (Comparison.radius_data D.C D.L).1.comp contDiffOn_fst hs
  have hq := (chartAction.contDiff.comp_contDiffOn hi).clm_apply hf.snd.fst
  have hv : ContDiffOn ℝ 2 (vector D ν e) H :=
    (unpack μ κ).symm.contDiff.comp_contDiffOn (hq.prodMk (ha.smul hf.snd.snd))
  have hc : ContDiff ℝ 2 (compactify : Point (μ + κ) → Point (μ + κ)) := by
    have hr : ContDiff ℝ 2 (fun x : Point (μ + κ) ↦ 1 + ‖x‖^2) :=
      contDiff_const.add (contDiff_id.norm_sq (𝕜 := ℝ))
    exact ((hr.sqrt (fun x ↦ by positivity)).inv (fun x ↦ by positivity)).smul contDiff_id
  have hh : ContDiff ℝ 2 singletonCoord := contDiff_euclidean.mpr fun _ ↦ contDiff_id
  exact (unpack 1 δ).symm.contDiff.comp_contDiffOn ((hh.comp_contDiffOn he).prodMk
    ((unpack κ (μ + κ)).symm.contDiff.comp_contDiffOn
      (hf.fst.prodMk (hc.comp_contDiffOn hv))))

#print axioms packet_smooth

end DefinableGradient.Bands.Atlas
