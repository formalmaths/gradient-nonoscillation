module

public import DefinableGradient.CapLabelSolve

/-! # Both derivative identities for the inverse coordinate -/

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

/-- Lemma 5.4(vi) (lem:cap-atlas, eq:cap-angular-derivative and
eq:cap-uniform). A second application of 3.23, now with the energy
given by the inverse label. Use only equality on the open cylinder
to pass to the supplied representative θ. -/
theorem chain (hν : ν ∈ D.parameters) (ho : IsOpen V) (hd : D.C.S.DefSet V)
    (he : ContDiffOn ℝ 2 e (V ×ˢ Ioo 0 ν.2))
    (hg : Cap.DefGraph D.C.S (V ×ˢ Ioo 0 ν.2) (singletonCoord ∘ e))
    (hm : ∀ z ∈ V ×ˢ Ioo 0 ν.2, (ν, z.1, e z) ∈ D.attained)
    (hf : ContDiffOn ℝ 2 (fun z ↦ selector D (ν, z.1, e z)) (V ×ˢ Ioo 0 ν.2))
    (hθ : ∀ z ∈ V ×ˢ Ioo 0 ν.2, θ z = (selector D (ν, z.1, e z)).1)
    (hy : y ∈ V) (hs : s ∈ Ioo 0 ν.2) :
    let x := selector D (ν, y, e (y, s))
    deriv (fun r ↦ e (y, r)) s = D.L.a y * ⟪x.2.2,deriv (fun r ↦ θ (y, r)) s⟫ ∧
      gradient (fun u ↦ e (u, s)) y = x.2.1 +
        D.L.a y • toEuclideanLin (jacobian (fun u ↦ θ (u, s)) y)ᵀ x.2.2 := by
  let C := DiskWork.selected (cap_level D hν)
  let H := V ×ˢ Ioo 0 ν.2
  have hH := ho.prod (isOpen_Ioo (a := (0 : ℝ)) (b := ν.2))
  have hz : (y, s) ∈ H := ⟨hy,hs⟩
  have hE : ∀ z ∈ H, (z.1, e z) ∈ C.E := fun _ h ↦ (energy_iff D hν).mpr (hm _ h)
  have hc : ContDiffOn ℝ 2 (fun z ↦ C.f (z.1, e z)) H :=
    hf.congr fun z _ ↦ (selector_eq D hν _).symm
  have hh := product_chain C hH (cylinder_def D hd _) he hg hE hc (y, s) hz
  have hde := (he.contDiffAt (hH.mem_nhds hz)).differentiableAt (by norm_num)
  have hdt := ((hf.fst.congr hθ).contDiffAt (hH.mem_nhds hz)).differentiableAt (by norm_num)
  have heq : θ =ᶠ[𝓝 (y, s)] (fun z ↦ C.σ (z.1, e z)) := by
    filter_upwards [hH.mem_nhds hz] with z hz'
    exact (hθ z hz').trans (congrArg Prod.fst (selector_eq D hν _))
  have hh' (d : Point μ × ℝ) :
      fderiv ℝ e (y, s) d = ⟪(selector D (ν, y, e (y, s))).2.1,d.1⟫ +
        D.L.a y * ⟪(selector D (ν, y, e (y, s))).2.2,fderiv ℝ θ (y, s) d⟫ := by
    rw [heq.fderiv_eq,selector_eq D hν]
    exact hh d
  dsimp only
  constructor
  · have h := hh' (0,1)
    rw [vertical hde,vertical hdt] at h
    simpa only [inner_zero_right,zero_add] using h
  · apply ext_inner_left ℝ
    intro d
    have h := hh' (d,0)
    rw [at_fixed hde,at_fixed hdt] at h
    rw [real_inner_comm _ d,inner_gradient_left,h,inner_add_right,
      real_inner_smul_right,DiskMetric.pair_transpose,jacobian,LinearEquiv.apply_symm_apply,
      ContinuousLinearMap.coe_coe,real_inner_comm d,
      real_inner_comm (fderiv ℝ (fun u ↦ θ (u, s)) y d)]

#print axioms chain

end DefinableGradient.Bands.Atlas
