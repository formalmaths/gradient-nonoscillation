module

public import DefinableGradient.ReturnHeightAreaPieces
import Mathlib.Tactic.Linarith

/-! # Lemma 6.6 (nri:height), the integrated radial bound -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.Height
open Filter Topology MeasureTheory
open scoped ENNReal

variable {ρ τ l b : ℝ} {n : ℕ+} {f : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}

/-- Lemma 6.6 (nri:height), eq:height-radial. Discard the zero-derivative
part and use Tonelli with the one-dimensional estimate at fixed s. -/
theorem radial_mass (_hρ : 0 < ρ) (hb : 0 < b)
    (hc : ∀ z ∈ S, ContDiffAt ℝ 1 f z) (hs : MeasurableSet S)
    (hsub : S ⊆ Icc (3 / 5 : ℝ) (9 / 10) ×ˢ Ioo 0 ρ)
    (hr : ∀ z ∈ S, |f z| ∈ Ioo b (2 * b))
    (hm : ∀ s ∈ Ioo 0 ρ, ∀ a ∈ Ioo b (2 * b),
      {v ∈ Icc (3 / 5 : ℝ) (9 / 10) | |f (v, s)| = a ∧ radial f v s ≠ 0}.encard ≤ n.val) :
    let g := fun z : ℝ × ℝ ↦ ENNReal.ofReal |radial f z.1 z.2|
    (∫⁻ z in S, g z) = ∫⁻ z in {z ∈ S | radial f z.1 z.2 ≠ 0}, g z ∧
    ∫⁻ z in S, g z ≤ ENNReal.ofReal (b * n.val * ρ) := by
  classical
  intro g
  have hd : ContinuousOn (fderiv ℝ f) S :=
    fun z hz ↦ ((hc z hz).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have hd' : ContinuousOn (fun z : ℝ × ℝ ↦ radial f z.1 z.2) S := by
    apply (hd.clm_apply (continuousOn_const (c := (1,0)))).congr
    intro z hz
    exact ((hc z hz).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)) |>.deriv
  have hmeas : Measurable (S.indicator g) :=
    (ENNReal.continuous_ofReal.comp_continuousOn hd'.abs).measurable_piecewise
      continuous_zero.continuousOn hs
  constructor
  · have hm' : MeasurableSet {z ∈ S | radial f z.1 z.2 ≠ 0} := by
      obtain ⟨Z,hZ,he⟩ := continuousOn_iff_isClosed.mp hd' {0} isClosed_singleton
      have hzero : MeasurableSet (S ∩ (fun z : ℝ × ℝ ↦ radial f z.1 z.2) ⁻¹' {0}) := by
        rw [inter_comm,he]
        exact hZ.measurableSet.inter hs
      convert hs.diff hzero using 1
      ext z
      simp
    rw [← lintegral_indicator hs,← lintegral_indicator hm']
    congr 1
    funext z
    by_cases h : radial f z.1 z.2 = 0 <;> simp [indicator_apply,g,h]
  let c := fun _ : ℝ ↦ (n.val : ℝ≥0∞) * ENNReal.ofReal b
  rw [← lintegral_indicator hs,Measure.volume_eq_prod,lintegral_prod_symm _ hmeas.aemeasurable]
  calc
    _ ≤ ∫⁻ s, (Ioo 0 ρ).indicator c s := by
      apply lintegral_mono
      intro s
      let V := {v : ℝ | (v,s) ∈ S}
      have hv : MeasurableSet V := hs.preimage (measurable_id.prodMk measurable_const)
      have he : (fun v ↦ S.indicator g (v,s)) = V.indicator
          (fun v ↦ ENNReal.ofReal |radial f v s|) := by
        funext v
        simp [V,g,indicator_apply]
      simp only [he,lintegral_indicator hv]
      by_cases ht : s ∈ Ioo 0 ρ
      · rw [indicator_of_mem ht]
        apply radial_slice (n := n) hb hc hs hr
        intro a ha
        refine (Set.encard_mono ?_).trans (hm s ht a ha)
        exact fun _ h ↦ ⟨(hsub h.1).1,h.2⟩
      · have he' : V = ∅ :=
          eq_empty_iff_forall_notMem.mpr (fun _ h ↦ ht (hsub h).2)
        simp [he']
    _ = _ := by
      unfold c
      rw [lintegral_indicator measurableSet_Ioo,setLIntegral_const,Real.volume_Ioo,sub_zero,
        ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hb.le,ENNReal.ofReal_natCast]
      ring

#print axioms radial_mass

end DefinableGradient.Return.Height
