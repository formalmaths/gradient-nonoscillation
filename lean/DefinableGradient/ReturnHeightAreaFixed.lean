module

public import DefinableGradient.ReturnHeightArea
public import DefinableGradient.ReturnHeightMetricPartials
import Mathlib.Tactic.Linarith

/-! # Lemma 6.6 (nri:height), area estimate for all rows at the chosen base -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.Height
open Filter Topology MeasureTheory
open scoped ENNReal

variable {ρ τ l b : ℝ} {n : ℕ+} {f : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}

open NormalChart
variable {C : Width} {q : ℕ} {W : Set (Point C.m)} {O : Set (Point C.m × ℝ)}
    {φ : (Point C.m × ℝ) × ℝ → Point q} {ξ : Point C.m}

/-- Lemma 6.6 (nri:height), eq:height-domain and eq:height-area for
one discarded row at ξ. Failure of the retention test gives the
pointwise derivative estimate used in the area formula. -/
theorem row_area (i : Fin q) (hb : 0 < b) (hτ : 0 < τ) (hl : 0 < l) (hρ : 0 < ρ)
    (hO : O ⊆ C.U ×ˢ Ioi (0 : ℝ)) (ho : IsOpen O)
    (hy : MapsTo (physical C) (W ×ˢ radialRange) O)
    (hφ : ContDiffOn ℝ 1 φ (O ×ˢ Ioo 0 ρ))
    (hm : ∀ s ∈ Ioo 0 ρ, ∀ a ∈ Ioo b (2 * b),
      {v ∈ radialRange | |row C φ i ξ v s| = a ∧
        deriv (fun r ↦ row C φ i ξ r s) v ≠ 0}.encard ≤ n.val)
    (hξ : ξ ∈ W) (hs : MeasurableSet (discarded C W b τ l ρ φ i ξ)) :
    volume (heightImage C W b τ l ρ φ i ξ) ≤
      ENNReal.ofReal ((3 * l / 10 + 4 * b * n.val / τ) * ρ) := by
  let g := fun z : ℝ × ℝ ↦ row C φ i ξ z.1 z.2
  have hc (z) (hz : z ∈ radialRange ×ˢ Ioo 0 ρ) : ContDiffAt ℝ 1 g z := by
    have h := row_smooth i hO ho hφ (z := ((ξ,z.1),z.2)) (hy ⟨hξ,hz.1⟩) hz.2
    have hp : ContDiffAt ℝ 1 (fun x : ℝ × ℝ ↦ ((ξ,x.1),x.2)) z :=
      (contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd
    exact h.comp z hp
  refine area (f := g) hρ hτ hl hb hc hs (fun z hz ↦ ⟨hz.1,hz.2.1⟩)
    (fun z hz ↦ hz.2.2.1) ?_ hm
  intro z hz
  rcases lt_or_ge |energy g z.1 z.2| l with h | h
  · exact h.le.trans (le_add_of_nonneg_right (by positivity))
  have hbad : τ * |energy g z.1 z.2| < 4 * |radial g z.1 z.2| :=
    lt_of_not_ge (fun h' ↦ hz.2.2.2 ⟨hξ,hz.1,hz.2.1,hz.2.2.1,h,h'⟩)
  have h' := (lt_inv_mul_iff₀ hτ).mpr hbad
  exact h'.le.trans (by rw [← mul_assoc,mul_comm τ⁻¹]; exact le_add_of_nonneg_left hl.le)

#print axioms row_area

/-- Lemma 6.6 (nri:height), eq:height-bad, eq:height-projection through
eq:height-image. Every height at a bad radius occurs in a discarded row. -/
theorem cover (hξ : ξ ∈ W) (hf : ∀ i, ξ ∉ failures C W b τ l ρ φ i) :
    badRadii C W b τ l ρ φ ξ ×ˢ Ioo b (2 * b) ⊆ ⋃ i, heightImage C W b τ l ρ φ i ξ := by
  rintro ⟨v,a⟩ ⟨⟨hv,hv'⟩,ha⟩
  obtain ⟨i,s,hs,he,hreg⟩ := hv' a ha
  have hret : ((ξ,v),s) ∉ retained C W b τ l ρ φ i :=
    fun h ↦ hf i ⟨hξ,v,hv,s,hs,h,hreg⟩
  refine mem_iUnion.mpr ⟨i,(v,s),⟨hv,hs,?_,hret⟩,?_⟩
  · exact he.symm ▸ ha
  · exact Prod.ext rfl he

#print axioms cover

/-- Lemma 6.6 (nri:height), final Fubini estimate using the product
of the bad radii and the entire open interval of heights. -/
theorem fixed_bound (hb : b ∈ Ioc (0 : ℝ) 1) (hτ : 0 < τ) (hl : 0 < l) (hρ : 0 < ρ)
    (hO : O ⊆ C.U ×ˢ Ioi (0 : ℝ)) (ho : IsOpen O)
    (hy : MapsTo (physical C) (W ×ˢ radialRange) O)
    (hφ : ContDiffOn ℝ 1 φ (O ×ˢ Ioo 0 ρ))
    (hcount : ∀ i, ∀ x ∈ W, ∀ s ∈ Ioo 0 ρ, ∀ a ∈ Ioo b (2 * b),
      {v ∈ radialRange | |row C φ i x v s| = a ∧
        deriv (fun r ↦ row C φ i x r s) v ≠ 0}.encard ≤ n.val)
    (hξ : ξ ∈ W) (hfail : ∀ i, ξ ∉ failures C W b τ l ρ φ i)
    (hbad : MeasurableSet (badRadii C W b τ l ρ φ ξ))
    (hdiscard : ∀ i, MeasurableSet (discarded C W b τ l ρ φ i ξ)) :
    volume (badRadii C W b τ l ρ φ ξ) ≤
      ENNReal.ofReal (2 * (q : ℝ) * (l + 4 * n.val / τ) * ρ / b) := by
  classical
  let B := badRadii C W b τ l ρ φ ξ
  let T := Ioo b (2 * b)
  let P := fun i ↦ heightImage C W b τ l ρ φ i ξ
  have harea (i) := row_area i hb.1 hτ hl hρ hO ho hy hφ (hcount i ξ hξ) hξ (hdiscard i)
  have hprod : volume (B ×ˢ T) = volume B * ENNReal.ofReal b := by
    have hs : MeasurableSet (B ×ˢ T) := hbad.prod measurableSet_Ioo
    have he : (fun v ↦ volume (Prod.mk v ⁻¹' (B ×ˢ T))) =
        B.indicator (fun _ ↦ volume T) := by
      funext v
      by_cases h : v ∈ B <;> simp [h,preimage]
    rw [Measure.volume_eq_prod,Measure.prod_apply hs,he,lintegral_indicator hbad,
      setLIntegral_const,mul_comm]
    unfold T
    rw [Real.volume_Ioo,show 2 * b - b = b by ring]
  rw [ENNReal.ofReal_div_of_pos hb.1,ENNReal.le_div_iff_mul_le
    (.inl (ENNReal.ofReal_pos.mpr hb.1).ne') (.inl ENNReal.ofReal_ne_top),← hprod]
  calc
    _ ≤ volume (⋃ i, P i) := measure_mono (cover hξ hfail)
    _ ≤ ∑' i, volume (P i) := measure_iUnion_le _
    _ ≤ ∑' _ : Fin q, ENNReal.ofReal ((3 * l / 10 + 4 * b * n.val / τ) * ρ) := by
      rw [tsum_fintype,tsum_fintype]
      exact Finset.sum_le_sum (fun i _ ↦ harea i)
    _ ≤ _ := by
      rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have he : 4 * b * n.val / τ ≤ 4 * n.val / τ :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith [hb.2] : 4 * b ≤ 4) (by positivity)) hτ.le
      have h : 3 * l / 10 + 4 * b * n.val / τ ≤ 2 * (l + 4 * n.val / τ) := by
        linarith [show (0 : ℝ) ≤ 4 * n.val / τ by positivity]
      calc
        _ ≤ (q : ℝ) * (2 * (l + 4 * n.val / τ) * ρ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hρ.le) (by positivity)
        _ = _ := by ring

#print axioms fixed_bound

end DefinableGradient.Return.Height
