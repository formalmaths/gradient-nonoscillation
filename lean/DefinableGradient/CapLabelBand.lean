module

public import DefinableGradient.CapLabelSpeed
public import DefinableGradient.CapLabelChain

/-! # Increasing label coordinates and the selected derivatives -/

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

/-- Lemma 5.4(iii)–(vi) (lem:cap-atlas). The increasing label,
regularity of the selected triple and both differential identities
for every representative agreeing on the cylinder. -/
theorem band (hS : AtlasGraph D (singletonCoord ∘ (label D a u v ∘ input D)))
    (w : F) (i : Fin (a w).j) (ht : readPair t ∈ D.parameters) :
    let V := base D w.val t
    let b := (readPair t).2
    let H := V ×ˢ Ioo 0 b
    ∃ e : Point μ × ℝ → ℝ, ContDiffOn ℝ 2 e H ∧ Cap.DefGraph D.C.S H (singletonCoord ∘ e) ∧
      ContDiffOn ℝ 2 (fun z ↦ selector D (readPair t, z.1, e z)) H ∧
      (∀ z ∈ H, (readPair t, z.1, e z) ∈ D.attained) ∧
      (∀ y ∈ V, StrictMonoOn (fun s ↦ e (y, s)) (Ioo 0 b) ∧
        BijOn (fun s ↦ e (y, s)) (Ioo 0 b) (Ioo ((a w).α (t, y) i) ((a w).β (t, y) i)) ∧
        ∀ s ∈ Ioo 0 b, label D a u v (external (t, y, e (y, s))) = s) ∧
      (∀ y ∈ V, ∀ E ∈ Ioo ((a w).α (t, y) i) ((a w).β (t, y) i),
        let σ := fun r ↦ (selector D (readPair t, y, r)).1
        ⟪(a w).ε i, deriv σ E⟫ = ∑ j, |deriv σ E j|) ∧
      ∀ y ∈ V, ∀ s ∈ Ioo 0 b, ∀ θ : Point μ × ℝ → Point κ,
        (∀ z ∈ H, θ z = (selector D (readPair t, z.1, e z)).1) →
        let x := selector D (readPair t, y, e (y, s))
        let d := deriv (fun r ↦ e (y, r)) s
        let p := deriv (fun r ↦ θ (y, r)) s
        ‖p‖ ≤ 2 * (κ : ℝ) ∧ 0 < d ∧ d = D.L.a y * ⟪x.2.2,p⟫ ∧
        gradient (fun u ↦ e (u, s)) y = x.2.1 +
          D.L.a y • toEuclideanLin (jacobian (fun u ↦ θ (u, s)) y)ᵀ x.2.2 := by
  intro V b H
  obtain ⟨e,he,hg,hm,hr,hder⟩ := solve_band D a ha hu hv hS w i ht
  have h := ha w
  have hs := h.2.2.2.2.2.2.2.2 t ht
  have hf : ContDiffOn ℝ 2 (fun z ↦ selector D (readPair t, z.1, e z)) H :=
    (hs.2.2.2.2.2.2.2 i).2.2.1.comp (contDiffOn_fst.prodMk he) hm
  have hmem (z) (hz : z ∈ H) : (readPair t, z.1, e z) ∈ D.attained :=
    strip_mem D h i (hm z hz)
  refine ⟨e,he,hg,hf,hmem,hr,fun y hy E hE ↦ ?_,fun y hy s h' θ hθ ↦ ?_⟩
  · exact (speed_control D a ha hu hv w i ht (y := y) (E := E) ⟨hy,hE⟩).1
  · have hm' := hm (y, s) ⟨hy,h'⟩
    obtain ⟨hp,_,_,heq,hb⟩ := hder y hy s h'
    have hc := speed_control D a ha hu hv w i ht (y := y) (E := e (y, s)) hm'
    exact ⟨angular_speed D h ht i hy h' he hm' hθ hp hc.2.2 (heq.le.trans hb),hp,
      chain D ht hs.1 (base_def D h t) he hg hmem hf hθ hy h'⟩

#print axioms band

end DefinableGradient.Bands.Atlas
