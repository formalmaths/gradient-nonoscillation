module

public import DefinableGradient.WorkOrderIntegral

/-! # The moving-endpoint Leibniz rule along the clipped path -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable {m : ℕ} {V : Set (Point m)} {f : Point m × ℝ → ℝ}
    {s t δ x b : ℝ} {y : Point m}

variable {z : ℝ → Point m} {ξ : ℝ → ℝ}

/-- Theorem 3.32 (nri:tilted:order, eq:work-derivative).
Chain rule applied to the two partial derivatives in the
Leibniz integral rule. -/
theorem leibniz (ho : IsOpen V) (hd : δ ∈ Ioo (0 : ℝ) 1)
    (hf : ContDiffOn ℝ 1 f (V ×ˢ Ioo 0 1)) (hy : z x ∈ V) (hb : ξ x ∈ Ioo 0 1)
    (hz : HasDerivAt z y x) (hξ : DifferentiableAt ℝ ξ x) :
    HasDerivAt (fun u ↦ integral f δ (z u, ξ u))
      ((∫ v in δ..ξ x, fderiv ℝ (fun a ↦ f (a,v)) (z x) y) + f (z x,ξ x) * deriv ξ x) x := by
  have h : DifferentiableAt ℝ (integral f δ) (z x,ξ x) :=
    ((integral_regular ho hd hf).contDiffAt
      ((ho.prod isOpen_Ioo).mem_nhds ⟨hy,hb⟩)).differentiableAt one_ne_zero
  have hdir : (y,deriv ξ x) = (y,(0 : ℝ)) + deriv ξ x • ((0 : Point m),(1 : ℝ)) := by simp
  have hh := h.hasFDerivAt.comp_hasDerivAt x (hz.prodMk hξ.hasDerivAt)
  rw [hdir,map_add,map_smul,EnergyBands.at_fixed h,EnergyBands.vertical h,
    integral_horizontal ho hd hf hy hb,integral_vertical hd hf hy hb,smul_eq_mul,
    mul_comm (deriv ξ x)] at hh
  exact hh

/-- Theorem 3.32 (nri:tilted:order, eq:work-clipped).
The compact image of the pair (base, clipped label) lies in
the open domain of the C¹ primitive. -/
theorem integral_lipschitz (ho : IsOpen V) (hd : δ ∈ Ioo (0 : ℝ) 1)
    (hf : ContDiffOn ℝ 1 f (V ×ˢ Ioo 0 1)) (hz : ContDiffOn ℝ 1 z (Icc s t))
    (hy : MapsTo z (Icc s t) V) (hb : MapsTo ξ (Icc s t) (Ioo 0 1))
    {K} (hξ : LipschitzOnWith K ξ (Icc s t)) :
    ∃ L, LipschitzOnWith L (fun x ↦ integral f δ (z x, ξ x)) (Icc s t) := by
  let p := fun x ↦ (z x,ξ x)
  let U := p '' Icc s t
  obtain ⟨L,hL⟩ := hz.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hp := hL.prodMk hξ
  have hU : IsCompact U := isCompact_Icc.image_of_continuousOn hp.continuousOn
  have h : LocallyLipschitzOn U (integral f δ) := by
    rintro _ ⟨x,hx,rfl⟩
    have hm : p x ∈ V ×ˢ Ioo (0 : ℝ) 1 := ⟨hy hx,hb hx⟩
    obtain ⟨B,A,ha,hB⟩ := ((integral_regular ho hd hf).contDiffAt
      ((ho.prod isOpen_Ioo).mem_nhds hm)).exists_lipschitzOnWith
    exact ⟨B,A,mem_nhdsWithin_of_mem_nhds ha,hB⟩
  obtain ⟨B,hB⟩ := h.exists_lipschitzOnWith_of_compact hU
  exact ⟨_,hB.comp hp (mapsTo_image p _)⟩

/-- Theorem 3.32 (nri:tilted:order, eq:work-derivative).
The moving-boundary term survives precisely at unclipped labels. -/
theorem clipped_band (ho : IsOpen V) (hd : δ ∈ Ioo (0 : ℝ) (1 / 2))
    (hf : ContDiffOn ℝ 1 f (V ×ˢ Ioo 0 1)) (hz : ContDiffOn ℝ 1 z (Icc s t))
    (hy : MapsTo z (Icc s t) V) (hc : ContinuousOn ξ (Icc s t))
    (ha : ∀ x ∈ Icc s t, ξ x ∈ Ioo 0 1 → ContDiffWithinAt ℝ 1 ξ (Icc s t) x) :
    let w := fun x ↦ integral f δ (z x, clip δ (ξ x))
    (∃ L, LipschitzOnWith L w (Icc s t)) ∧
    ∀ᵐ x : ℝ, x ∈ Ioo s t → HasDerivAt w
      ((∫ v in δ..clip δ (ξ x), fderiv ℝ (fun a ↦ f (a,v)) (z x) (deriv z x)) +
        if δ < ξ x ∧ ξ x < 1 - δ then f (z x,ξ x) * deriv ξ x else 0) x := by
  obtain ⟨K,hK⟩ := clip_lipschitz hd hc ha
  have hmem : δ ∈ Ioo (0 : ℝ) 1 := ⟨hd.1,hd.2.trans (by norm_num)⟩
  have hξ (x) : (clip δ ∘ ξ) x ∈ Ioo 0 1 :=
    Icc_subset_Ioo hd.1 (sub_lt_self 1 hd.1) ((clip_data hd).2 (ξ x)).1
  refine ⟨integral_lipschitz ho hmem hf hz hy (fun x _ ↦ hξ x) hK,?_⟩
  filter_upwards [clip_derivative hd hc hK] with x h hx
  obtain ⟨h₁,h₂,h₃⟩ := h hx
  have hzx := (hz.contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt one_ne_zero
  have hv := leibniz ho hmem hf (hy (Ioo_subset_Icc_self hx)) (hξ x) hzx.hasDerivAt h₁
  apply hv.congr_deriv
  congr 1
  split
  · rename_i h
    rw [h₂ h,Function.comp_apply,((clip_data hd).2 _).2.2.2 h]
  · rename_i h
    rw [h₃ h,mul_zero]

#print axioms leibniz
#print axioms integral_lipschitz
#print axioms clipped_band

end DefinableGradient.Levels.WorkOrder
