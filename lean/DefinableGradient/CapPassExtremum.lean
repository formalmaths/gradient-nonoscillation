module

public import DefinableGradient.CapPassRate

/-! # The extremal zero in the direction prescribed by the endpoint -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Passage
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar
variable (D : ComparisonData) {y : Point (D.C.m + 1)} {r a b c : ℝ}
local notation "μ" => D.C.m + 1
local notation "κ₀" => D.C.k.val
local notation "V₀" => D.vEnd r y
local notation "P₀" => D.pEnd r y
local notation "t₀" => D.L.a y
local notation "L₀" => toEuclideanLin (D.R y)
local notation "R₀" => jacobian (D.σEnd r) y
local notation "Δ₀" => D.diff (D.E r)
local notation "ε₀" => (1 - 2 * r / D.radius)

/-- Lemma 5.15 (nri:cap:end, eq:cap-passage). The endpoint sign
is +1 on the left and −1 on the right. -/
theorem sign (hr : r ∈ ({0,D.radius} : Set ℝ)) :
    (r = 0 ∧ ε₀ = 1) ∨ (r = D.radius ∧ ε₀ = -1) := by
  rcases hr with h|h
  · exact Or.inl ⟨h,by rw [h]; norm_num⟩
  · have hr' : r = D.radius := h
    right
    refine ⟨hr',?_⟩
    rw [hr',mul_div_cancel_right₀ _ D.size.1.ne']
    norm_num

/-- Lemma 5.15 (nri:cap:end, eq:cap-passage). Apply the intermediate
and extreme value theorems to maximize εc over the zeros of Δ.
A second zero in the selected direction would violate maximality. -/
theorem extreme (hab : a < b) (hd : ContinuousOn Δ₀ (Icc a b))
    (hs : ((r = 0 ∧ Δ₀ a ≤ 0 ∧ 0 < Δ₀ b) ∨ (r = D.radius ∧ Δ₀ a < 0 ∧ 0 ≤ Δ₀ b))) :
    ∃ c ∈ Icc a b, Δ₀ c = 0 ∧
      (∀ d ∈ Icc a b, Δ₀ d = 0 → ε₀ * d ≤ ε₀ * c) ∧
      ∃ γ : ℝ, 0 < γ ∧ ∀ t ∈ Ioo 0 γ, c + ε₀ * t ∈ Icc a b ∧ 0 < ε₀ * Δ₀ (c + ε₀ * t) := by
  have hz : (0:ℝ) ∈ Icc (Δ₀ a) (Δ₀ b) :=
    hs.elim (fun h ↦ ⟨h.2.1,h.2.2.le⟩) (fun h ↦ ⟨h.2.1.le,h.2.2⟩)
  obtain ⟨w,hw,hz'⟩ := intermediate_value_Icc hab.le hd hz
  obtain ⟨c,⟨hc,he⟩,hmax⟩ := (compact_zero_set isCompact_Icc hd).exists_isMaxOn
    ⟨w,hw,hz'⟩ ((continuous_const (y := ε₀)).mul continuous_id).continuousOn
  have hm (d) (hi : d ∈ Icc a b) (h : Δ₀ d = 0) : ε₀ * d ≤ ε₀ * c :=
    hmax (show d ∈ {t ∈ Icc a b | Δ₀ t = 0} from ⟨hi,h⟩)
  refine ⟨c,hc,he,hm,?_⟩
  rcases hs with ⟨hr,_,hr'⟩|⟨hr,hl,_⟩
  · have hε : ε₀ = 1 := by rw [hr]; norm_num
    have hcb := hc.2.lt_of_ne (fun e ↦ hr'.ne' (e ▸ he))
    refine ⟨b-c,sub_pos.mpr hcb,fun t ht ↦ ?_⟩
    simp only [hε,one_mul]
    have ht' : c + t ∈ Icc a b :=
      ⟨hc.1.trans (le_add_of_nonneg_right ht.1.le),by linarith only [ht.2]⟩
    refine ⟨ht',?_⟩
    by_contra! hneg
    obtain ⟨d,hi,h⟩ := intermediate_value_Icc ht'.2
      (hd.mono (Icc_subset_Icc ht'.1 le_rfl)) (show (0:ℝ) ∈ Icc _ _ from ⟨hneg,hr'.le⟩)
    have h' := hm d ⟨ht'.1.trans hi.1,hi.2⟩ h
    rw [hε] at h'
    linarith only [h',hi.1,ht.1]
  · have hε : ε₀ = -1 := by
      rw [hr,mul_div_cancel_right₀ _ D.size.1.ne']
      norm_num
    have hac := hc.1.lt_of_ne (fun e ↦ hl.ne (e.symm ▸ he))
    refine ⟨c-a,sub_pos.mpr hac,fun t ht ↦ ?_⟩
    simp only [hε,neg_one_mul,← sub_eq_add_neg,neg_pos]
    have ht' : c - t ∈ Icc a b :=
      ⟨by linarith only [ht.2],(sub_le_self _ ht.1.le).trans hc.2⟩
    refine ⟨ht',?_⟩
    by_contra! hpos
    obtain ⟨d,hi,h⟩ := intermediate_value_Icc ht'.1
      (hd.mono (Icc_subset_Icc le_rfl ht'.2)) (show (0:ℝ) ∈ Icc _ _ from ⟨hl.le,hpos⟩)
    have h' := hm d ⟨hi.1,hi.2.trans ht'.2⟩ h
    rw [hε] at h'
    linarith only [h',hi.2,ht.1]

#print axioms sign
#print axioms extreme

end DefinableGradient.Bands.Passage
