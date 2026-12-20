module

public import DefinableGradient.CapLabelSolve

/-! # Uniform angular speed in label coordinates -/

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

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-angular-derivative). The chain
rule bounds the new angular speed by (∂E u)(∂s F), at most 2k. -/
theorem angular_speed (h : Listed D W A) (ht : readPair t ∈ D.parameters) (i : Fin A.j)
    (hy : y ∈ base D W t) (hs : s ∈ Ioo 0 (readPair t).2)
    (he : ContDiffOn ℝ 2 e (base D W t ×ˢ Ioo 0 (readPair t).2))
    (hm : (y, e (y, s)) ∈ strip D W A i t)
    (hθ : ∀ z ∈ base D W t ×ˢ Ioo 0 (readPair t).2,
      θ z = (selector D (readPair t, z.1, e z)).1)
    (hp : 0 < deriv (fun r ↦ e (y, r)) s) {r : ℝ}
    (hr : ‖deriv (fun E ↦ (selector D (readPair t, y, E)).1) (e (y, s))‖ ≤ r)
    (hb : (readPair t).2 * r * deriv (fun r ↦ e (y, r)) s ≤ 2 * (κ : ℝ) * (readPair t).2) :
    ‖deriv (fun r ↦ θ (y, r)) s‖ ≤ 2 * (κ : ℝ) := by
  let σ := fun E ↦ (selector D (readPair t, y, E)).1
  obtain ⟨ho,_,hf,_⟩ := (h.2.2.2.2.2.2.2.2 t ht).2.2.2.2.2.2.2 i
  have hc : DifferentiableAt ℝ σ (e (y, s)) :=
    ((hf.fst.contDiffAt (ho.mem_nhds hm)).differentiableAt (by norm_num)).comp _
      (differentiableAt_const _ |>.prodMk differentiableAt_id)
  have hd := ((h.2.2.2.2.2.2.2.2 t ht).1.prod isOpen_Ioo).mem_nhds
    (show (y, s) ∈ base D W t ×ˢ Ioo 0 (readPair t).2 from ⟨hy,hs⟩)
  have he' : DifferentiableAt ℝ (fun r ↦ e (y, r)) s :=
    ((he.contDiffAt hd).differentiableAt (by norm_num)).comp _
      (differentiableAt_const _ |>.prodMk differentiableAt_id)
  have h' : (fun r ↦ θ (y, r)) =ᶠ[𝓝 s] σ ∘ (fun r ↦ e (y, r)) :=
    Eventually.mono (isOpen_Ioo.mem_nhds hs) (fun x hx ↦ hθ (y, x) ⟨hy,hx⟩)
  rw [h'.deriv_eq,(hc.hasDerivAt.scomp s he'.hasDerivAt).deriv,norm_smul,
    Real.norm_eq_abs,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left hr hp.le).trans ?_
  apply (mul_le_mul_iff_left₀ ht.2.1).mp
  convert hb using 1
  ring

#print axioms angular_speed

end DefinableGradient.Bands.Atlas
