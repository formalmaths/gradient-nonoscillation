module

public import DefinableGradient.CapLabelSection

/-! # Smoothness on open cap strips and definability of the active section -/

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

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-increment and eq:cap-span).
The signed expressions on the section, including the zero vertical
derivative of the span. -/
theorem smooth_strip (h : Listed D W A) (ht : readPair t ∈ D.parameters) (i : Fin A.j) :
    let B := strip D W A i t
    let u := fun z ↦ increment D A i (external (t, z))
    let v := fun z ↦ span D A i (external (t, z))
    ContDiffOn ℝ 2 u B ∧ ContDiffOn ℝ 2 v B ∧
      ∀ y E, deriv (fun r ↦ v (y, r)) E = 0 := by
  intro B u v
  obtain ⟨_,_,_,_,hl,hh,_,hs⟩ := h.2.2.2.2.2.2.2.2 t ht
  have hl' := (contDiffOn_pi.mp hl) i
  have hh' := (contDiffOn_pi.mp hh) i
  have hm : MapsTo Prod.fst B (base D W t) := fun _ hz ↦ hz.1
  have hσ := (hs i).2.2.1.fst
  have hu : u = fun z ↦ ⟪A.ε i, (selector D (readPair t, z)).1 - A.low (t, z.1) i⟫ := by
    funext z
    rw [show u z = increment D A i (external (t, z)) from rfl,
      increment,(slice_location D t z).1,(slice_location D t z).2]
  have hv : v = fun z ↦ ⟪A.ε i, A.high (t, z.1) i - A.low (t, z.1) i⟫ := by
    funext z
    rw [show v z = span D A i (external (t, z)) from rfl,span,(slice_location D t z).1]
  rw [hu,hv]
  exact ⟨(innerSL ℝ (A.ε i)).contDiff.comp_contDiffOn
      (hσ.sub (hl'.comp contDiffOn_fst hm)),
    (innerSL ℝ (A.ε i)).contDiff.comp_contDiffOn
      ((hh'.comp contDiffOn_fst hm).sub (hl'.comp contDiffOn_fst hm)),
    fun y E ↦ deriv_const E ⟪A.ε i, A.high (t, y) i - A.low (t, y) i⟫⟩

/-- Lemma 5.4 (lem:cap-atlas). At fixed t the active domain is
open and definable. Its points have neighborhoods inside a single
open strip on which the glued functions agree with the formulas. -/
theorem active_section (a : F → Lists D) [Finite F] (ha : ∀ w, Listed D w.val (a w))
    (ht : readPair t ∈ D.parameters) :
    let R := {z : Point μ × ℝ | external (t, z) ∈ active D a}
    IsOpen R ∧ D.C.S.DefSet (Cap.pair '' R) ∧
      ∀ z ∈ R, ∃ (w : F) (i : Fin (a w).j), z ∈ strip D w.val (a w) i t := by
  intro R
  have hr (z) : z ∈ R ↔ ∃ (w : F) (i : Fin (a w).j), z ∈ strip D w.val (a w) i t := by
    change external (t, z) ∈ active D a ↔ _
    simp only [active,mem_iUnion]
    exact exists_congr fun w ↦ exists_congr fun i ↦ section_region D (ha w) i t z
  have he : R = ⋃ w : F, ⋃ i, strip D w.val (a w) i t := by
    ext z
    simpa only [mem_iUnion] using hr z
  refine ⟨?_,?_,fun z ↦ (hr z).mp⟩
  · rw [he]
    exact isOpen_iUnion fun w ↦ isOpen_iUnion fun i ↦
      (profile_strip D (ha w) ht i).2.1
  · rw [he]
    simp only [image_iUnion]
    apply iff_test (Test.ex (fun w : F ↦ fun x ↦
        ∃ i, x ∈ Cap.pair '' strip D w.val (a w) i t)
      (fun w ↦ Test.ex _ (fun i ↦ (profile_strip D (ha w) ht i).2.2.1)))
    intro x
    exact ⟨fun ⟨w,i,h⟩ ↦ mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨i,h⟩⟩,
      fun h ↦ let ⟨w,hw⟩ := mem_iUnion.mp h; ⟨w,mem_iUnion.mp hw⟩⟩

#print axioms smooth_strip
#print axioms active_section

end DefinableGradient.Bands.Atlas
