module

public import DefinableGradient.CapLabelUnit

/-! # Cap diameter and signed endpoint span -/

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

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-span). The span at a fixed
parameter is a function on the base alone. -/
def width (A : Lists D) (i : Fin A.j) (t : Point (κ + 1)) (y : Point μ) :=
  ⟪A.ε i, A.high (t, y) i - A.low (t, y) i⟫

/-- Lemma 5.4 (lem:cap-atlas). Eliminate E from the span on each strip. -/
theorem width_eq (h : Listed D W A) (i : Fin A.j)
    (hv : EqOn v (span D A i) (region D W A i))
    {z : Point μ × ℝ} (hz : z ∈ strip D W A i t) :
    v (external (t, z)) = width D A i t z.1 := by
  rw [hv ((section_region D h i t z).mpr hz),span,(slice_location D t z).1]
  rfl

/-- Lemma 5.4 (lem:cap-atlas). Regularity of the span before inversion. -/
theorem width_smooth (h : Listed D W A) (ht : readPair t ∈ D.parameters)
    (i : Fin A.j) : ContDiffOn ℝ 2 (width D A i t) (base D W t) := by
  obtain ⟨_,_,_,_,hl,hu,_⟩ := h.2.2.2.2.2.2.2.2 t ht
  exact (innerSL ℝ (A.ε i)).contDiff.comp_contDiffOn
    (((contDiffOn_pi.mp hu) i).sub ((contDiffOn_pi.mp hl) i))

/-- Lemma 5.4 (lem:cap-atlas, following eq:cap-unit). A cap of
radius b has diameter at most 2b. -/
theorem cap_diameter (hν : ν ∈ D.parameters) : Metric.diam (D.capAt ν) ≤ 2 * ν.2 := by
  apply Metric.diam_le_of_forall_dist_le (mul_nonneg (by norm_num) hν.2.1.le)
  intro x hx y hy
  apply (dist_triangle_right x y ν.1).trans
  rw [dist_eq_norm,dist_eq_norm,two_mul]
  exact add_le_add hx.2 hy.2

/-- Lemma 5.4 (lem:cap-atlas). The two limiting angles lie in the
cap. Bound the signed difference using each of its k coordinates. -/
theorem width_bound (h : Listed D W A) (ht : readPair t ∈ D.parameters) (i : Fin A.j)
    (hy : y ∈ base D W t) :
    A.low (t, y) i ∈ D.capAt (readPair t) ∧ A.high (t, y) i ∈ D.capAt (readPair t) ∧
    width D A i t y ≤ 2 * (κ : ℝ) * (readPair t).2 := by
  have hs := h.2.2.2.2.2.2.2.2 t ht
  have hh := (hs.2.2.2.2.2.2.1 y hy).1 i
  obtain ⟨_,hl,hu⟩ := (hs.2.2.2.2.2.2.2 i).2.2.2 y hy
  have hm (E) (he : E ∈ Ioo (A.α (t, y) i) (A.β (t, y) i)) :
      (selector D (readPair t, y, E)).1 ∈ D.capAt (readPair t) :=
    in_cap D (z := (readPair t, y, E)) (strip_mem D (t := t) (z := (y, E)) h i ⟨hy,he⟩)
  have hc := (cap_data D ht).2.1.isClosed
  have hL := hc.mem_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr hl)
    (Eventually.mono (Ioo_mem_nhdsGT hh) hm)
  have hU := hc.mem_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr hu)
    (Eventually.mono (Ioo_mem_nhdsLT hh) hm)
  refine ⟨hL,hU,?_⟩
  have hb := (Metric.dist_le_diam_of_mem (cap_data D ht).2.1.isBounded hU hL).trans
    (cap_diameter D ht)
  rw [dist_eq_norm] at hb
  rw [width,PiLp.inner_apply]
  calc
    _ ≤ ∑ _ : Fin κ, 2 * (readPair t).2 := by
      apply Finset.sum_le_sum
      intro j _
      have hj := (PiLp.norm_apply_le (A.high (t, y) i - A.low (t, y) i) j).trans hb
      rw [Real.norm_eq_abs] at hj
      rw [Real.inner_apply]
      apply (le_abs_self _).trans
      have hε : |A.ε i j| = 1 := by rcases h.2.2.1 i j with h|h <;> rw [h] <;> norm_num
      rw [abs_mul,hε,one_mul]
      exact hj
    _ = _ := by simp; ring

#print axioms width
#print axioms width_eq
#print axioms width_smooth
#print axioms cap_diameter
#print axioms width_bound

end DefinableGradient.Bands.Atlas
