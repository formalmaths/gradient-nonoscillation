module

public import DefinableGradient.WidthsOriginalLength
import Mathlib.Tactic.Linarith

/-! # The truncated speed integral on the right tail -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations.Widths
open Blocks

variable {J O : Set ℝ} {a b c t s : ℝ} {k : ℕ+} {u : ℝ → Point k}
local notation "O₀" => Set.inter J (Ioi a)
local notation "H₀" => (fun r ↦ (‖u r‖ : EReal))

/-- Corollary 8.8 (nri:allwidths, eq:obs-length).
Exhaust the right tail by a countable cofinal family of closed intervals.
Monotone convergence and the compact arc length formula identify the
integral with the supremum over all upper endpoints of such intervals. -/
theorem tail_length (ho : IsOpen J) (hj : Convex ℝ J) (hb : b ∈ O₀)
    (ht : t ∈ J ∩ Ioi b) (hc : ContDiffOn ℝ 1 u O₀) (M : ℝ) :
    let f := fun r ↦ ENNReal.ofReal ‖deriv u r‖
    let L := ⨆ s : ↥(J ∩ Ioi t), (totalVariation (Icc t s.val) u).toENNReal
    (∫⁻ r in {r ∈ O₀ | t ≤ r ∧ ‖u r‖ ≤ M}, f r) ≤ (∫⁻ r in O₀ ∩ Ici t, f r) ∧
      (∫⁻ r in O₀ ∩ Ici t, f r) = L ∧ L ≤ (totalVariation (J ∩ Ioi b) u).toENNReal := by
  intro f L
  have hO : IsOpen O₀ := ho.inter isOpen_Ioi
  have hs (s : ↥(J ∩ Ioi t)) : Icc t s.val ⊆ J ∩ Ioi b :=
    fun _ hr ↦ ⟨hj.ordConnected.out ht.1 s.property.1 hr, lt_of_lt_of_le ht.2 hr.1⟩
  have hs' (s : ↥(J ∩ Ioi t)) : Icc t s.val ⊆ O₀ ∩ Ici t :=
    fun r hr ↦ ⟨⟨(hs s hr).1, lt_trans hb.2 (hs s hr).2⟩, hr.1⟩
  have he (s : ↥(J ∩ Ioi t)) :
      (∫⁻ r in Icc t s.val, f r) = (totalVariation (Icc t s.val) u).toENNReal :=
    length_formula hO hc (le_of_lt s.property.2) ((hs' s).trans inter_subset_left)
  refine ⟨lintegral_mono_set (fun _ hr ↦ ⟨hr.1, hr.2.1⟩), le_antisymm ?_ ?_, ?_⟩
  · obtain ⟨s, hs₁, hs₂⟩ := later ho ht.1
    have hop : IsOpen (J ∩ Ioi t) := ho.inter isOpen_Ioi
    have hs : s ∈ interior (J ∩ Ioi t) := by rw [hop.interior_eq]; exact ⟨hs₁, hs₂⟩
    obtain ⟨w, hw, hcof⟩ := oriented_sequence hs (show IsSign 1 from Or.inr rfl)
    simp only [hop.interior_eq, one_mul] at hw hcof
    let v := fun i ↦ (⟨w i, hw i⟩ : ↥(J ∩ Ioi t))
    have hu : O₀ ∩ Ici t = ⋃ i, Icc t (v i).val := by
      refine Subset.antisymm ?_ (iUnion_subset fun i ↦ hs' (v i))
      intro r hr
      obtain ⟨x, hx, hrx⟩ := later ho hr.1.1
      let x' : ↥(J ∩ Ioi t) := ⟨x, hx, lt_of_le_of_lt hr.2 hrx⟩
      obtain ⟨i, hi⟩ := (hcof _ x'.property).exists
      exact mem_iUnion.mpr ⟨i, hr.2, hrx.le.trans hi.le⟩
    have hdir : Directed (· ⊆ ·) (fun i ↦ Icc t (v i).val) := by
      intro i j
      rcases le_total (v i) (v j) with h | h
      · exact ⟨j, Icc_subset_Icc le_rfl h, Subset.rfl⟩
      · exact ⟨i, Subset.rfl, Icc_subset_Icc le_rfl h⟩
    rw [hu, setLIntegral_iUnion_of_directed f hdir]
    refine iSup_le fun i ↦ ?_
    rw [he]
    exact le_iSup (fun s : ↥(J ∩ Ioi t) ↦ (totalVariation (Icc t s.val) u).toENNReal) (v i)
  · refine iSup_le fun s ↦ ?_
    rw [← he]
    exact lintegral_mono_set (hs' s)
  · exact iSup_le fun s ↦ EReal.toENNReal_le_toENNReal (variation_mono (hs s))

/-- Corollary 8.8 (nri:allwidths, part (vi), eq:obs-truncated).
A finite limiting norm gives a finite-variation tail. At positive infinity
the truncated set misses an entire tail and the integral there is zero. -/
theorem truncated (ho : IsOpen J) (hj : Convex ℝ J) (hne : (J ∩ Ioi a).Nonempty)
    {l : EReal} (hl : Tendsto H₀ (endFilter O₀) (𝓝 l))
    (hbound : ∀ s ∈ O₀, l < ⊤ → ∃ b ∈ J ∩ Ioi s, ∃ w : Point k,
      totalVariation (J ∩ Ioi b) u < ⊤ ∧ EndZero O₀ (fun r ↦ ‖u r - w‖) ∧
        (‖w‖ : EReal) = l) :
    ∀ M : ℝ, 0 < M → ContDiffOn ℝ 1 u O₀ → ∃ b ∈ O₀, ∀ t ∈ J ∩ Ioi b,
      (∫⁻ r in {r ∈ O₀ | t ≤ r ∧ ‖u r‖ ≤ M}, ENNReal.ofReal ‖deriv u r‖) < ⊤ := by
  intro M _hM hc
  let E := {r ∈ O₀ | ‖u r‖ ≤ M}
  have htail : ∃ b ∈ O₀, totalVariation (J ∩ Ioi b) u < ⊤ ∨ E ∩ (J ∩ Ioi b) = ∅ := by
    rcases lt_or_eq_of_le (show l ≤ ⊤ from le_top) with hfin | rfl
    · obtain ⟨s, hs⟩ := hne
      obtain ⟨b, hb, _, hvar, _, _⟩ := hbound s hs hfin
      exact ⟨b, ⟨hb.1, lt_trans hs.2 hb.2⟩, Or.inl hvar⟩
    · obtain ⟨b, hb, h⟩ := (eventually_tail (O := O₀) (ho.inter isOpen_Ioi) hne).mp
        (hl.eventually_const_lt (EReal.coe_lt_top M))
      refine ⟨b, hb, Or.inr (eq_empty_iff_forall_notMem.mpr ?_)⟩
      intro r hr
      exact (h _ ⟨hr.1.1, hr.2.2⟩).not_ge (EReal.coe_le_coe hr.1.2)
  obtain ⟨b, hb, h⟩ := htail
  refine ⟨b, hb, ?_⟩
  intro t ht
  obtain ⟨h₁, h₂, h₃⟩ := tail_length ho hj hb ht hc M
  rcases h with hv | hem
  · have hnonneg : 0 ≤ totalVariation (J ∩ Ioi b) u := le_sSup (Or.inl rfl)
    have hfin := EReal.toENNReal_lt_toENNReal hnonneg hv
    rw [EReal.toENNReal_top] at hfin
    exact (h₁.trans_eq h₂).trans_lt (h₃.trans_lt hfin)
  · have he : {r ∈ O₀ | t ≤ r ∧ ‖u r‖ ≤ M} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      have h' : r ∈ E ∩ (J ∩ Ioi b) :=
        ⟨⟨hr.1, hr.2.2⟩, hr.1.1, lt_of_lt_of_le ht.2 hr.2.1⟩
      exact notMem_empty _ (hem ▸ h')
    simp [he]

#print axioms tail_length
#print axioms truncated

end DefinableGradient.Observations.Widths
