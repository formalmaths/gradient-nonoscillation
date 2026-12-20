module

public import DefinableGradient.CapLabelSection

/-! # The differential of a cap level in every direction -/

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

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-level-differential). Apply 3.23
to the two coordinate projections and split the angular differential
into its horizontal and vertical parts. -/
theorem level_differential (ht : readPair t ∈ D.parameters)
    {B : Set (Point μ × ℝ)} (ho : IsOpen B) (hd : D.C.S.DefSet (Cap.pair '' B))
    (hm : ∀ z ∈ B, (readPair t, z) ∈ D.attained)
    (hf : ContDiffOn ℝ 2 (fun z ↦ selector D (readPair t, z)) B)
    {y : Point μ} {E : ℝ} (hz : (y, E) ∈ B) (w : Point μ) (r : ℝ) :
    let f := fun z ↦ selector D (readPair t, z)
    r = ⟪(f (y, E)).2.1, w⟫ + D.L.a y * ⟪(f (y, E)).2.2,
      fderiv ℝ (fun x ↦ (f (x, E)).1) y w + r • deriv (fun s ↦ (f (y, s)).1) E⟫ := by
  let C := DiskWork.selected (cap_level D ht)
  have hs : B ⊆ C.E := fun z h ↦ (energy_iff D ht).mpr (hm z h)
  have he : (fun z ↦ selector D (readPair t, z)) = C.f := funext (selector_eq D ht)
  let σ := fun z : Point μ × ℝ ↦ (selector D (readPair t, z)).1
  have hσ : ContDiffOn ℝ 2 σ B := hf.fst
  rw [he] at hf
  have hh := product_chain C (e := Prod.snd) ho hd contDiffOn_snd (energy_def C hd)
    (fun _ h ↦ hs h) hf _ hz (w, r)
  have hdiff := (hσ.contDiffAt (ho.mem_nhds hz)).differentiableAt (by norm_num)
  have hsplit : fderiv ℝ σ (y, E) (w, r) =
      fderiv ℝ (fun x ↦ σ (x, E)) y w + r • deriv (fun s ↦ σ (y, s)) E := by
    calc
      _ = fderiv ℝ σ (y, E) ((w,0) + r • ((0,1) : Point μ × ℝ)) := by
        congr 1
        ext <;> simp
      _ = _ := by rw [map_add,map_smul,at_fixed hdiff,vertical hdiff]
  change fderiv ℝ (@Prod.snd (Point μ) ℝ) (y, E) (w, r) =
    ⟪C.qstar (y, E),w⟫ + C.a y * ⟪C.Astar (y, E),fderiv ℝ (fun z ↦ (C.f z).1) (y, E) (w, r)⟫ at hh
  rw [← he] at hh
  rw [fderiv_snd] at hh
  have hh' : r = ⟪(C.f (y, E)).2.1,w⟫ + D.L.a y *
      ⟪(C.f (y, E)).2.2, fderiv ℝ σ (y, E) (w, r)⟫ := hh
  rw [hsplit] at hh'
  have eq := selector_eq D ht (y, E)
  change r = ⟪(selector D (readPair t, y, E)).2.1,w⟫ + D.L.a y *
    ⟪(selector D (readPair t, y, E)).2.2, fderiv ℝ (fun x ↦ σ (x, E)) y w +
      r • deriv (fun s ↦ σ (y, s)) E⟫
  rw [eq]
  exact hh'

#print axioms level_differential

end DefinableGradient.Bands.Atlas
