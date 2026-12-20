module

public import DefinableGradient.ReturnHeightAreaImage
import Mathlib.Tactic.Linarith

/-! # Lemma 6.6 (nri:height), area bound for one comparison row -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.Height
open Filter Topology MeasureTheory
open scoped ENNReal

variable {ρ τ l b : ℝ} {n : ℕ+} {f : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}

/-- Lemma 6.6 (nri:height), eq:height-area. Apply the triangular image
bound and integrate the derivative bound on S. The parameter rectangle
has area 3ρ/10 and eq:height-radial controls the second summand. -/
theorem area (hρ : 0 < ρ) (hτ : 0 < τ) (hl : 0 < l) (hb : 0 < b)
    (hc : ∀ z ∈ Icc (3 / 5 : ℝ) (9 / 10) ×ˢ Ioo 0 ρ, ContDiffAt ℝ 1 f z)
    (hs : MeasurableSet S) (hsub : S ⊆ Icc (3 / 5 : ℝ) (9 / 10) ×ˢ Ioo 0 ρ)
    (hr : ∀ z ∈ S, |f z| ∈ Ioo b (2 * b))
    (he : ∀ z ∈ S, |energy f z.1 z.2| ≤ l + 4 * τ⁻¹ * |radial f z.1 z.2|)
    (hm : ∀ s ∈ Ioo 0 ρ, ∀ a ∈ Ioo b (2 * b),
      {v ∈ Icc (3 / 5 : ℝ) (9 / 10) | |f (v, s)| = a ∧ radial f v s ≠ 0}.encard ≤ n.val) :
    volume ((fun z ↦ (z.1, |f z|)) '' S) ≤
      ENNReal.ofReal ((3 * l / 10 + 4 * b * n.val / τ) * ρ) := by
  have hd (z) (hz : z ∈ S) := hc z (hsub hz)
  have hrad := (radial_mass hρ hb hd hs hsub hr hm).2
  have hvol : volume S ≤ ENNReal.ofReal (3 / 10 * ρ) := by
    refine (measure_mono hsub).trans (le_of_eq ?_)
    rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Ioo,sub_zero,
      show (9 / 10 : ℝ) - 3 / 5 = 3 / 10 by norm_num,ENNReal.ofReal_mul (by norm_num)]
  refine (image_estimate hs hd (fun z hz ↦ abs_pos.mp (hb.trans (hr z hz).1))).trans ?_
  let c := fun z : ℝ × ℝ ↦ ENNReal.ofReal |radial f z.1 z.2|
  calc
    _ ≤ ∫⁻ z in S, ENNReal.ofReal l + ENNReal.ofReal (4 * τ⁻¹) * c z := by
      apply setLIntegral_mono' hs
      intro z hz
      apply (ENNReal.ofReal_le_ofReal (he z hz)).trans
      rw [ENNReal.ofReal_add hl.le (by positivity),ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal l * volume S +
        ENNReal.ofReal (4 * τ⁻¹) * ∫⁻ z in S, c z := by
      rw [lintegral_add_left measurable_const,setLIntegral_const,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal l * ENNReal.ofReal (3 / 10 * ρ) +
        ENNReal.ofReal (4 * τ⁻¹) * ENNReal.ofReal (b * n.val * ρ) :=
      add_le_add (mul_le_mul_right hvol _) (mul_le_mul_right hrad _)
    _ = _ := by
      rw [← ENNReal.ofReal_mul hl.le,← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

#print axioms area

end DefinableGradient.Return.Height
