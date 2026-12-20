module

public import DefinableGradient.CapLabelGraph

/-! # All inverse labels on an open band -/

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

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-inverse). Solve on the whole
label cylinder and specialize the implicit derivative identity with
the cap diameter bound. -/
theorem solve_band (hS : AtlasGraph D (singletonCoord ∘ (label D a u v ∘ input D)))
    (w : F) (i : Fin (a w).j) (ht : readPair t ∈ D.parameters) :
    let V := base D w.val t
    let b := (readPair t).2
    let H := V ×ˢ Ioo 0 b
    let B := strip D w.val (a w) i t
    let L := width D (a w) i t
    ∃ e : Point μ × ℝ → ℝ, ContDiffOn ℝ 2 e H ∧ Cap.DefGraph D.C.S H (singletonCoord ∘ e) ∧
      (∀ z ∈ H, (z.1, e z) ∈ B) ∧
      (∀ y ∈ V, StrictMonoOn (fun s ↦ e (y, s)) (Ioo 0 b) ∧
        BijOn (fun s ↦ e (y, s)) (Ioo 0 b) (Ioo ((a w).α (t, y) i) ((a w).β (t, y) i)) ∧
        ∀ s ∈ Ioo 0 b, label D a u v (external (t, y, e (y, s))) = s) ∧
      ∀ y ∈ V, ∀ s ∈ Ioo 0 b,
        let d := deriv (fun r ↦ e (y, r)) s
        let r := deriv (fun r ↦ u (external (t, y, r))) (e (y, s))
        0 < d ∧ d = r⁻¹ * (L y / b) ∧ 0 < b * r * d ∧ b * r * d = L y ∧
          L y ≤ 2 * (κ : ℝ) * b := by
  intro V b H B L
  let g := fun z ↦ u (external (t, z))
  have hb : 0 < b := ht.2.1
  have h := ha w
  have hd := base_def D h t
  have ho := (h.2.2.2.2.2.2.2.2 t ht).1
  have hr (y) (hy : y ∈ V) := increment_range D h ht i hy (hu w i)
    (positive D a ha hu hv w i ht hy)
  obtain ⟨e,hm,he,hm'⟩ := root (g := g) (L := L)
    (a := fun y ↦ (a w).α (t, y) i) (c := fun y ↦ (a w).β (t, y) i)
    (B := B) (V := V) hb rfl hr
  have hs (z) (hz : z ∈ H) (E) (hE : (z.1, E) ∈ B) :
      z.2 = label D a u v (external (t, z.1, E)) ↔ E = e z :=
    (label_iff D a w h ht i (hv w i) hE (hr _ hz.1).1 _).trans (he z hz E hE)
  obtain ⟨_,hB,hBd,_⟩ := profile_strip D h ht i
  have hg : ContDiffOn ℝ 2 g B :=
    (smooth_strip D h ht i).1.congr
      (fun z hz ↦ hu w i ((section_region D h i t z).mpr hz))
  have hp (z) (hz : z ∈ B) : 0 < deriv (fun r ↦ g (z.1, r)) z.2 :=
    positive D a ha hu hv w i ht hz.1 _ hz.2
  obtain ⟨hc,hder⟩ := inverse_regular hb ho hB hg (width_smooth D h ht i) hp
    (fun _ hy ↦ (hr _ hy).1) hm he
  refine ⟨e,hc,root_def D hd hBd hS (fun z hz ↦ strip_mem D h i hz) hm hs,hm,
    fun y hy ↦ ⟨(hm' _ hy).1,(hm' _ hy).2,fun s h' ↦ ?_⟩,fun y hy s h' ↦ ?_⟩
  · exact ((hs (y, s) ⟨hy,h'⟩ _ (hm (y, s) ⟨hy,h'⟩)).mpr rfl).symm
  · obtain ⟨h1,h2,h3,h4⟩ := hder y hy s h'
    exact ⟨h1,h2,h3,h4,(width_bound D h ht i hy).2.2⟩

#print axioms solve_band

end DefinableGradient.Bands.Atlas
