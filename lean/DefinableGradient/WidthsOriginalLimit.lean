module

public import DefinableGradient.ClockEnergyPath
import Mathlib.Tactic.Linarith

/-! # Monotone convergence of the extended profile norm -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations.Widths
open Blocks

variable {J O : Set ℝ} {a b c t s : ℝ} {k : ℕ+} {u : ℝ → Point k}
local notation "O₀" => Set.inter J (Ioi a)
local notation "H₀" => (fun r ↦ (‖u r‖ : EReal))

/-- Corollary 8.8 (nri:allwidths, part (i)).
One can move strictly to the right from any point of an open interval. -/
theorem later (ho : IsOpen O) (hs : s ∈ O) : ∃ t ∈ O, s < t := by
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hs)
  refine ⟨s + δ / 2, hd ?_, by linarith⟩
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
  linarith

/-- Corollary 8.8 (nri:allwidths, parts (i),(ii)).
Eventual estimates on the endpoint filter hold on open tails, also
when the interval is unbounded above. -/
theorem eventually_tail (ho : IsOpen O) (hne : O.Nonempty) {p : ℝ → Prop} :
    (∀ᶠ r in endFilter O, p r) ↔ ∃ c ∈ O, ∀ r ∈ O ∩ Ioi c, p r := by
  have : Nonempty O := hne.to_subtype
  rw [endFilter, eventually_map, eventually_atTop]
  constructor
  · rintro ⟨c, h⟩
    exact ⟨c, c.property, fun r hr ↦ h ⟨r, hr.1⟩ (le_of_lt hr.2)⟩
  · rintro ⟨c, hc, h⟩
    obtain ⟨d, hd, hcd⟩ := later ho hc
    exact ⟨⟨d, hd⟩, fun t ht ↦ h _ ⟨t.property, hcd.trans_le ht⟩⟩

/-- Corollary 8.8 (nri:allwidths, part (i)).
Apply monotone convergence on the cofinal tail where a single sign
works. The positive sign allows divergence to positive infinity. -/
theorem monotone_limit (ho : IsOpen J) (hc : c ∈ O₀) {σ : ℝ}
    (hσ : σ = -1 ∨ σ = 1) (hm : MonotoneOn (fun r ↦ σ * ‖u r‖) (J ∩ Ioi c)) :
    let l := liminf H₀ (endFilter O₀)
    limsup H₀ (endFilter O₀) = l ∧ Tendsto H₀ (endFilter O₀) (𝓝 l) := by
  obtain ⟨d, hd, hcd⟩ := later ho hc.1
  let d' : ↥O₀ := ⟨d, hd, lt_trans hc.2 hcd⟩
  have : Nonempty ↥O₀ := ⟨d'⟩
  have : (endFilter O₀).NeBot := by unfold endFilter; infer_instance
  let H : ↥O₀ → EReal := fun t ↦ H₀ (max d' t).val
  have hmem (t : ↥O₀) : (max d' t).val ∈ J ∩ Ioi c :=
    ⟨(max d' t).property.1, lt_of_lt_of_le hcd (show d' ≤ max d' t from le_max_left _ _)⟩
  have hmono {r t : ↥O₀} (hrt : r ≤ t) :=
    hm (hmem r) (hmem t) (show max d' r ≤ max d' t from max_le_max_left _ hrt)
  have hex : ∃ l : EReal, Tendsto H atTop (𝓝 l) := by
    rcases hσ with rfl | rfl
    · have ha : Antitone H := by
        intro r t hrt
        exact EReal.coe_le_coe (by simpa only [neg_one_mul, neg_le_neg_iff] using hmono hrt)
      exact ⟨_, tendsto_atTop_iInf ha⟩
    · have ha : Monotone H := by
        intro r t hrt
        exact EReal.coe_le_coe (by simpa only [one_mul] using hmono hrt)
      exact ⟨_, tendsto_atTop_iSup ha⟩
  obtain ⟨l, hl⟩ := hex
  have h : Tendsto H₀ (endFilter O₀) (𝓝 l) := by
    apply tendsto_map'_iff.mpr
    apply hl.congr'
    filter_upwards [eventually_ge_atTop d'] with t ht
    simp only [H, max_eq_right ht, Function.comp_apply]
  exact ⟨h.limsup_eq.trans h.liminf_eq.symm, h.liminf_eq.symm ▸ h⟩

/-- Corollary 8.8 (nri:allwidths, before eq:obs-width-bound).
For a finite limit, take a tail strictly beyond s on which the norm is
bounded by the limit plus one. -/
theorem finite_bound (ho : IsOpen J) (hs : s ∈ O₀) {l : EReal}
    (hl : Tendsto H₀ (endFilter O₀) (𝓝 l)) (hfin : l < ⊤) :
    ∃ t ∈ J ∩ Ioi s, ∀ r ∈ J ∩ Ioi t, ‖u r‖ ≤ l.toReal + 1 := by
  have : Nonempty ↥O₀ := ⟨⟨s, hs⟩⟩
  have : (endFilter O₀).NeBot := by unfold endFilter; infer_instance
  have h₀ : 0 ≤ l := ge_of_tendsto hl (Eventually.of_forall fun _ ↦ EReal.coe_nonneg.mpr
    (norm_nonneg _))
  have hlt : l < ((l.toReal + 1 : ℝ) : EReal) :=
    lt_of_eq_of_lt (EReal.coe_toReal hfin.ne (ne_of_gt (EReal.bot_lt_zero.trans_le h₀))).symm
      (EReal.coe_lt_coe (by linarith))
  obtain ⟨c, hc, h⟩ := (eventually_tail (O := O₀) (ho.inter isOpen_Ioi) ⟨s, hs⟩).mp
    (hl.eventually_lt_const hlt)
  have hm : max s c ∈ J := by
    rcases max_choice s c with h | h
    · rw [h]; exact hs.1
    · rw [h]; exact hc.1
  obtain ⟨t, ht, hmax⟩ := later ho hm
  rw [max_lt_iff] at hmax
  refine ⟨t, ⟨ht, hmax.1⟩, ?_⟩
  intro r hr
  exact (EReal.coe_lt_coe_iff.mp (h r ⟨⟨hr.1, lt_trans hs.2 (hmax.1.trans hr.2)⟩,
    hmax.2.trans hr.2⟩)).le

#print axioms later
#print axioms eventually_tail
#print axioms monotone_limit
#print axioms finite_bound

end DefinableGradient.Observations.Widths
