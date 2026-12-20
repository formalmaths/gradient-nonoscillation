module

public import DefinableGradient.CapLabelRange

/-! # The glued spans are strictly positive -/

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

variable (a : F → Lists D) [Finite F] (ha : ∀ w, Listed D w.val (a w))
    (hu : ∀ w i, EqOn u (increment D (a w) i) (region D w.val (a w) i))
    (hv : ∀ w i, EqOn v (span D (a w) i) (region D w.val (a w) i))

include ha hu hv

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-unit). Use the level chain
rule on the full active section and specialize to a given band. -/
theorem speed_control (w : F) (i : Fin (a w).j) (ht : readPair t ∈ D.parameters)
    (hz : (y, E) ∈ strip D w.val (a w) i t) :
    let σ := fun r ↦ (selector D (readPair t, y, r)).1
    let g := fun r ↦ u (external (t, y, r))
    ⟪(a w).ε i, deriv σ E⟫ = ∑ j, |deriv σ E j| ∧
      0 < ‖deriv σ E‖ ∧ ‖deriv σ E‖ ≤ deriv g E := by
  obtain ⟨ho,hd,_⟩ := active_section D a ha ht
  obtain ⟨_,_,hf,hm⟩ := active_regular D a ha ht hu hv
  exact (unit D (ha w) ht i ho hd (fun z h ↦ (hm z h).1) hf
    (fun z h ↦ mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨i,(section_region D (ha w) i t z).mpr h⟩⟩)
    (hu w i) hz).2

/-- Lemma 5.4 (lem:cap-atlas). Positive derivative on the whole
open energy interval. -/
theorem positive (w : F) (i : Fin (a w).j) (ht : readPair t ∈ D.parameters)
    (hy : y ∈ base D w.val t)
    (E : ℝ) (he : E ∈ Ioo ((a w).α (t, y) i) ((a w).β (t, y) i)) :
    0 < deriv (fun r ↦ u (external (t, y, r))) E :=
  let h := speed_control D a ha hu hv w i ht (y := y) (E := E) ⟨hy,he⟩
  h.2.1.trans_le h.2.2

/-- Lemma 5.4 (lem:cap-atlas). On 𝔇 the increment lies strictly
between zero and the positive span, also at arbitrary cap parameters. -/
theorem active_bounds {x : Point ρ} (hx : x ∈ active D a) :
    read D x ∈ D.attained ∧ 0 < u x ∧ u x < v x := by
  obtain ⟨w,hw⟩ := mem_iUnion.mp hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hw
  have hz := (section_iff D (ha w) i x).mp hi
  have ht := ((ha w).1 hi.1).1
  have hp := positive D a ha hu hv w i ht hz.1
  have hr := (increment_range D (ha w) ht i hz.1 (hu w i) hp).2.2.1 hz.2
  have he : external ((location D x).1,(read D x).2) = x := by
    simp only [external,location,read,pair_read,split_coords]
  have hh := width_eq D (ha w) i (hv w i) hz
  rw [he] at hh
  change u (external ((location D x).1,(read D x).2)) ∈
    Ioo 0 (width D (a w) i (location D x).1 (read D x).2.1) at hr
  rw [he,← hh] at hr
  exact ⟨region_sub D (ha w) i hi,hr⟩

#print axioms speed_control
#print axioms positive
#print axioms active_bounds

end DefinableGradient.Bands.Atlas
