module

public import DefinableGradient.WidthsOriginalLimit
import Mathlib.Tactic.Linarith

/-! # The finite profile limit and the cluster implication -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations.Widths
open Blocks

variable {J O : Set ℝ} {a b c t s : ℝ} {k : ℕ+} {u : ℝ → Point k}
local notation "O₀" => Set.inter J (Ioi a)
local notation "H₀" => (fun r ↦ (‖u r‖ : EReal))

/-- Corollary 8.8 (nri:allwidths, eq:obs-width-bound).
Restrict convergence to O, then identify the limiting norm by the
reverse triangle inequality. -/
theorem identify_limit (ho : IsOpen J) (hs : s ∈ O₀) {l : EReal}
    (hl : Tendsto H₀ (endFilter O₀) (𝓝 l)) {w : Point k}
    (hw : EndZero J (fun r ↦ ‖u r - w‖)) :
    EndZero O₀ (fun r ↦ ‖u r - w‖) ∧ (‖w‖ : EReal) = l := by
  have : Nonempty ↥O₀ := ⟨⟨s, hs⟩⟩
  have : (endFilter O₀).NeBot := by unfold endFilter; infer_instance
  have hO : IsOpen O₀ := ho.inter isOpen_Ioi
  have he : EndZero O₀ (fun r ↦ ‖u r - w‖) := by
    intro δ hδ
    obtain ⟨c, hc, h⟩ := hw δ hδ
    have hm : max s c ∈ J := by
      rcases max_choice s c with h | h
      · rw [h]; exact hs.1
      · rw [h]; exact hc
    exact ⟨max s c, ⟨hm, lt_of_lt_of_le hs.2 (le_max_left _ _)⟩,
      fun r hr ↦ h r ⟨hr.1.1, lt_of_le_of_lt (le_max_right _ _) hr.2⟩⟩
  refine ⟨he, tendsto_nhds_unique ?_ hl⟩
  apply EReal.tendsto_coe.mpr
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨c, hc, h⟩ := he δ hδ
  apply (eventually_tail hO ⟨s, hs⟩).mpr
  refine ⟨c, hc, ?_⟩
  intro r hr
  rw [Real.dist_eq]
  exact (abs_norm_sub_norm_le _ _).trans_lt (h r hr)

/-- Corollary 8.8 (nri:allwidths, part (v)).
A cluster value forces ℓ ≤ ‖w‖, so the finite-limit estimate applies.
The triangle inequality then identifies w with that limit. -/
theorem cluster (ho : IsOpen J) (hne : (J ∩ Ioi a).Nonempty) {l : EReal}
    (hl : Tendsto H₀ (endFilter O₀) (𝓝 l))
    (hbound : ∀ s ∈ O₀, l < ⊤ → ∃ b ∈ J ∩ Ioi s, ∃ w : Point k,
      totalVariation (J ∩ Ioi b) u < ⊤ ∧ EndZero O₀ (fun r ↦ ‖u r - w‖) ∧
        (‖w‖ : EReal) = l) :
    ∀ w : Point k, EndLowerZero O₀ (fun r ↦ ‖u r - w‖) → EndZero O₀ (fun r ↦ ‖u r - w‖) := by
  intro w hw
  have hle : l ≤ (‖w‖ : EReal) := by
    by_contra! hlt
    obtain ⟨y, hy, hyl⟩ := EReal.exists_between_coe_real hlt
    have hw' := EReal.coe_lt_coe_iff.mp hy
    obtain ⟨c, hc, h⟩ := (eventually_tail (O := O₀) (ho.inter isOpen_Ioi) hne).mp
      (hl.eventually_const_lt hyl)
    obtain ⟨r, hr, hsmall⟩ := hw (y - ‖w‖) (sub_pos.mpr hw') c hc
    have hlarge := EReal.coe_lt_coe_iff.mp (h r hr)
    change ‖u r - w‖ < y - ‖w‖ at hsmall
    linarith [norm_sub_norm_le (u r) w]
  obtain ⟨s, hs⟩ := hne
  obtain ⟨_, _, v, _, hv, _⟩ := hbound s hs (hle.trans_lt (EReal.coe_lt_top _))
  have he : v = w := by
    by_contra hne'
    let δ := ‖v - w‖ / 2
    have hδ : 0 < δ := half_pos (norm_sub_pos_iff.mpr hne')
    obtain ⟨c, hc, h⟩ := hv δ hδ
    obtain ⟨r, hr, hsmall⟩ := hw δ hδ c hc
    have hsmall' : ‖u r - v‖ < δ := h _ hr
    change ‖u r - w‖ < δ at hsmall
    rw [norm_sub_rev] at hsmall'
    unfold δ at hsmall hsmall'
    linarith [norm_sub_le_norm_sub_add_norm_sub v (u r) w]
  rwa [← he]

variable (C : Clock) {z : ℝ} {Ω : Set (Point C.n)} {f : Point C.n → Point k}
local notation "J₀" => oriented C.I z
local notation "x₀" => turn C.θ z

/-- Corollary 8.8 (nri:allwidths, parts (i),(ii)).
Apply Corollary 8.5(i) to the scalar norm and Corollary 8.5(ii) to f
on the tail where the bound ℓ + 1 holds. -/
theorem norm_and_bound (hv : VariationStatement) (hz : z ∈ C.Z) (ha : a ∈ J₀)
    (hΩ : Ω ⊆ C.U) (hdef : C.S.DefSet Ω) (hx : x₀ '' (J₀ ∩ Ioi a) ⊆ Ω)
    (hf : C.S.DefMap Ω f) (hh : C.S.DefScalar Ω (fun x ↦ ‖f x‖)) :
    let O := J₀ ∩ Ioi a
    let u := f ∘ x₀
    let h := fun r ↦ (‖u r‖ : EReal)
    let l := liminf h (endFilter O)
    limsup h (endFilter O) = l ∧ Tendsto h (endFilter O) (𝓝 l) ∧
    ∀ s ∈ O, l < ⊤ → ∃ b ∈ J₀ ∩ Ioi s, ∃ w : Point k,
      totalVariation (J₀ ∩ Ioi b) u < ⊤ ∧ EndZero O (fun r ↦ ‖u r - w‖) ∧
        (‖w‖ : EReal) = l := by
  intro O u h l
  have ho : IsOpen J₀ := by
    rw [C.oriented_eq hz]
    exact isOpen_interior.preimage (continuous_const.mul continuous_id)
  have hsub : O ⊆ J₀ ∩ x₀ ⁻¹' Ω := fun r hr ↦ ⟨hr.1, hx (mem_image_of_mem _ hr)⟩
  obtain ⟨c, hc, σ, hσ, hm⟩ := (hv C 1 Ω hΩ hdef (fun x ↦ singletonCoord ‖f x‖) hh).1
    z hz a ha hsub
  have hsign : MonotoneOn (fun r ↦ σ 0 * ‖u r‖) (J₀ ∩ Ioi c) := hm 0
  obtain ⟨he, hlim⟩ := monotone_limit ho hc (hσ 0) hsign
  refine ⟨he, hlim, ?_⟩
  intro s hs hl
  obtain ⟨t, ht, hbd⟩ := finite_bound ho hs hlim hl
  have ht' : J₀ ∩ Ioi t ⊆ O :=
    fun _ hr ↦ ⟨hr.1, lt_trans hs.2 (lt_trans ht.2 hr.2)⟩
  have hb : BddAbove ((fun r ↦ ‖f (x₀ r)‖) '' (J₀ ∩ Ioi t)) := by
    refine ⟨l.toReal + 1, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact hbd r hr
  obtain ⟨b, hb, w, hvb, hw⟩ := (hv C k Ω hΩ hdef f hf).2.1 z hz t ht.1
    (ht'.trans hsub) hb
  exact ⟨b, ⟨hb.1, lt_trans ht.2 hb.2⟩, w, hvb, identify_limit ho hs hlim hw⟩

#print axioms identify_limit
#print axioms cluster
#print axioms norm_and_bound

end DefinableGradient.Observations.Widths
