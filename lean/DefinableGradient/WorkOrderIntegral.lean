module

public import DefinableGradient.WorkOrderClip
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # Leibniz rule on the interior of an energy band -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable {m : ℕ} {V : Set (Point m)} {f : Point m × ℝ → ℝ}
    {s t δ x b : ℝ} {y : Point m}

/-- Theorem 3.32 (nri:tilted:order, eq:work-clipped).
A primitive with its lower limit fixed strictly inside the band. -/
def integral (f : Point m × ℝ → ℝ) (δ : ℝ) (z : Point m × ℝ) :=
  ∫ v in δ..z.2, f (z.1,v)

/-- Theorem 3.32 (nri:tilted:order, eq:work-derivative).
Joint C¹ regularity in the Leibniz rule. For fixed interior
lower limit the affine substitution reduces to a fixed interval. -/
theorem integral_regular (ho : IsOpen V) (hd : δ ∈ Ioo (0 : ℝ) 1)
    (hf : ContDiffOn ℝ 1 f (V ×ˢ Ioo 0 1)) :
    ContDiffOn ℝ 1 (integral f δ) (V ×ˢ Ioo 0 1) := by
  let D := V ×ˢ Ioo (0 : ℝ) 1
  let G := fun (z : Point m × ℝ) (u : ℝ) ↦ f (z.1,(z.2 - δ) * u + δ)
  have hG : ContDiffOn ℝ 1 (Function.uncurry G) (D ×ˢ uIcc (0 : ℝ) 1) := by
    let H := fun p : (Point m × ℝ) × ℝ ↦ (p.1.1,(p.1.2 - δ) * p.2 + δ)
    have hH : ContDiff ℝ 1 H :=
      contDiff_fst.fst.prodMk
        (((contDiff_fst.snd.sub contDiff_const).mul contDiff_snd).add contDiff_const)
    apply hf.comp hH.contDiffOn
    rintro ⟨⟨z,v⟩,u⟩ ⟨⟨hz,hv⟩,hu⟩
    rw [uIcc_of_le zero_le_one] at hu
    refine ⟨hz,?_⟩
    change (v - δ) * u + δ ∈ Ioo (0 : ℝ) 1
    rw [show (v - δ) * u + δ = (1-u) • δ + u • v by simp only [smul_eq_mul]; ring]
    exact convex_Ioo _ _ hd hv (sub_nonneg.mpr hu.2) hu.1 (by ring)
  have hp : ContDiffOn ℝ 1 (fun z ↦ ∫ u in (0 : ℝ)..1, G z u) D :=
    ContDiffOn.parametric_intervalIntegral (n := 1) (f := G) (ho.prod isOpen_Ioo) hG
  refine ((contDiffOn_snd.sub (contDiffOn_const (c := δ))).smul hp).congr ?_
  intro z _
  have he := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
    (fun v ↦ f (z.1,v)) (z.2 - δ) δ
  rw [mul_zero,zero_add,mul_one,sub_add_cancel] at he
  exact he.symm

/-- Theorem 3.32 (nri:tilted:order, eq:work-derivative).
The horizontal derivative is the integral of the horizontal
derivative on the compact interval between the two limits. -/
theorem integral_horizontal (ho : IsOpen V) (hd : δ ∈ Ioo (0 : ℝ) 1)
    (hf : ContDiffOn ℝ 1 f (V ×ˢ Ioo 0 1)) (hy : y ∈ V) (hb : b ∈ Ioo (0 : ℝ) 1)
    (c : Point m) :
    fderiv ℝ (fun z ↦ integral f δ (z,b)) y c =
      ∫ v in δ..b, fderiv ℝ (fun z ↦ f (z,v)) y c := by
  have hh : ContDiffOn ℝ 1 f (V ×ˢ uIcc δ b) :=
    hf.mono (prod_mono_right (ordConnected_Ioo.uIcc_subset hd hb))
  have h := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (f := Function.curry f) (ho.mem_nhds hy) (a := δ) (b := b) hh
  have hc : ContinuousOn (fun v ↦ fderiv ℝ (fun z ↦ f (z,v)) y) (uIcc δ b) :=
    (ContDiffOn.fderiv_left (𝕜 := ℝ) (f := Function.curry f) ho (n := 0)
      (s := uIcc δ b) hh).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ h ↦ ⟨hy,h⟩)
  rw [show fderiv ℝ (fun z ↦ integral f δ (z,b)) y = _ from h.fderiv]
  exact ContinuousLinearMap.intervalIntegral_apply hc.intervalIntegrable c

/-- Theorem 3.32 (nri:tilted:order, eq:work-derivative).
The upper-limit derivative is the integrand itself. -/
theorem integral_vertical (hd : δ ∈ Ioo (0 : ℝ) 1)
    (hf : ContDiffOn ℝ 1 f (V ×ˢ Ioo 0 1)) (hy : y ∈ V) (hb : b ∈ Ioo (0 : ℝ) 1) :
    deriv (fun v ↦ integral f δ (y,v)) b = f (y,b) := by
  have hc : ContinuousOn (fun v ↦ f (y,v)) (Ioo 0 1) :=
    hf.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ h ↦ ⟨hy,h⟩)
  exact (intervalIntegral.integral_hasDerivAt_right
    (hc.mono (ordConnected_Ioo.uIcc_subset hd hb)).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioo b hb)
    (hc.continuousAt (isOpen_Ioo.mem_nhds hb))).deriv

#print axioms integral_vertical
#print axioms integral
#print axioms integral_regular
#print axioms integral_horizontal

end DefinableGradient.Levels.WorkOrder
