module

public import DefinableGradient.CapLabelSpan

/-! # The range of the signed increment -/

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

/-- Lemma 5.4 (lem:cap-atlas, following eq:cap-unit). Take the
one-sided limits of the signed increment and apply the mean and
intermediate value theorems on the full open energy interval. -/
theorem increment_range (h : Listed D W A) (ht : readPair t ∈ D.parameters)
    (i : Fin A.j) (hy : y ∈ base D W t)
    (hu : EqOn u (increment D A i) (region D W A i))
    (hp : ∀ E ∈ Ioo (A.α (t, y) i) (A.β (t, y) i),
      0 < deriv (fun r ↦ u (external (t, y, r))) E) :
    let I := Ioo (A.α (t, y) i) (A.β (t, y) i)
    let g := fun r ↦ u (external (t, y, r))
    let L := width D A i t y
    0 < L ∧ StrictMonoOn g I ∧ BijOn g I (Ioo 0 L) := by
  intro I g L
  have hs := h.2.2.2.2.2.2.2.2 t ht
  have ha := (hs.2.2.2.2.2.2.1 y hy).1 i
  obtain ⟨_,hl,hh⟩ := (hs.2.2.2.2.2.2.2 i).2.2.2 y hy
  let f := fun E ↦ ⟪A.ε i, (selector D (readPair t, y, E)).1 - A.low (t, y) i⟫
  have he : EqOn g f I := by
    intro E hE
    change u (external (t, y, E)) = _
    rw [hu ((section_region D h i t (y, E)).mpr ⟨hy,hE⟩),increment,
      (slice_location D t (y, E)).1,(slice_location D t (y, E)).2]
  refine interval_range ha ?_ hp ?_ ?_
  · exact fun E hE ↦
      (differentiableAt_of_deriv_ne_zero (hp E hE).ne').continuousAt.continuousWithinAt
  · have hL := (tendsto_const_nhds (x := A.ε i)).inner (𝕜 := ℝ)
      ((tendsto_iff_norm_sub_tendsto_zero.mpr hl).sub_const (A.low (t, y) i))
    have h' : Tendsto f (𝓝[>] (A.α (t, y) i)) (𝓝 0) := by
      simpa only [sub_self,inner_zero_right] using hL
    exact h'.congr' (Eventually.mono (Ioo_mem_nhdsGT ha) (fun _ hx ↦ (he hx).symm))
  · have h' : Tendsto f (𝓝[<] (A.β (t, y) i)) (𝓝 L) :=
      (tendsto_const_nhds (x := A.ε i)).inner (𝕜 := ℝ)
        ((tendsto_iff_norm_sub_tendsto_zero.mpr hh).sub_const (A.low (t, y) i))
    exact h'.congr' (Eventually.mono (Ioo_mem_nhdsLT ha) (fun _ hx ↦ (he hx).symm))


#print axioms increment_range

end DefinableGradient.Bands.Atlas
