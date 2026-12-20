module

public import DefinableGradient.CapLabelSmooth
public import DefinableGradient.CapLabelDifferential

/-! # The smooth active section -/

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

/-- Lemma 5.4 (lem:cap-atlas, before eq:cap-level-differential).
On the full active section all three maps are C² and ∂E v vanishes.
The neighborhoods used for differentiating are original open strips. -/
theorem active_regular (a : F → Lists D) [Finite F] (ha : ∀ w, Listed D w.val (a w))
    (ht : readPair t ∈ D.parameters) {u v : Point ρ → ℝ}
    (hu : ∀ w i, EqOn u (increment D (a w) i) (region D w.val (a w) i))
    (hv : ∀ w i, EqOn v (span D (a w) i) (region D w.val (a w) i)) :
    let R := {z : Point μ × ℝ | external (t, z) ∈ active D a}
    let g := fun z ↦ u (external (t, z))
    let L := fun z ↦ v (external (t, z))
    ContDiffOn ℝ 2 g R ∧ ContDiffOn ℝ 2 L R ∧
    ContDiffOn ℝ 2 (fun z ↦ selector D (readPair t, z)) R ∧
    ∀ z ∈ R, (readPair t, z) ∈ D.attained ∧ deriv (fun E ↦ L (z.1, E)) z.2 = 0 := by
  intro R g L
  have h (z) (hz : z ∈ R) : ContDiffAt ℝ 2 g z ∧ ContDiffAt ℝ 2 L z ∧
      ContDiffAt ℝ 2 (fun z ↦ selector D (readPair t, z)) z ∧
      (readPair t, z) ∈ D.attained ∧ deriv (fun E ↦ L (z.1, E)) z.2 = 0 := by
    obtain ⟨w,i,hi⟩ := (active_section D a ha ht).2.2 z hz
    obtain ⟨ho,_,hf,_⟩ := ((ha w).2.2.2.2.2.2.2.2 t ht).2.2.2.2.2.2.2 i
    obtain ⟨hg,hL,hd⟩ := smooth_strip D (ha w) ht i
    have hB := ho.mem_nhds hi
    have he : L =ᶠ[𝓝 z] fun z ↦ span D (a w) i (external (t, z)) :=
      Eventually.mono hB (fun x hx ↦ hv w i ((section_region D (ha w) i t x).mpr hx))
    refine ⟨(hg.contDiffAt hB).congr_of_eventuallyEq ?_,
      (hL.contDiffAt hB).congr_of_eventuallyEq he,hf.contDiffAt hB,
      strip_mem D (ha w) i hi,?_⟩
    · exact Eventually.mono hB (fun x hx ↦ hu w i ((section_region D (ha w) i t x).mpr hx))
    · have hc : Tendsto (fun E ↦ (z.1, E)) (𝓝 z.2) (𝓝 z) :=
        continuousAt_const.prodMk_nhds continuousAt_id
      exact (he.comp_tendsto hc).deriv_eq.trans (hd z.1 z.2)
  exact ⟨fun z hz ↦ (h z hz).1.contDiffWithinAt,fun z hz ↦ (h z hz).2.1.contDiffWithinAt,
    fun z hz ↦ (h z hz).2.2.1.contDiffWithinAt,fun z hz ↦ (h z hz).2.2.2⟩

#print axioms active_regular

end DefinableGradient.Bands.Atlas
