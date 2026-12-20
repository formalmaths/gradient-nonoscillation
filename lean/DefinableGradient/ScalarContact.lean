module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Sign
import Mathlib.Tactic.Linarith

/-! # The scalar contact test, §2.3 -/

public section
open Set Filter Topology
namespace DefinableGradient

/-- Lemma 2.38 (lem:scalar-contact).
The two maps on the compact interval are represented by ambient functions.
The sign assumption uses the ordinary derivative only at interior points. -/
theorem scalar_contact (I : Set ℝ) (hI : IsCompact I) (hc : Convex ℝ I)
    (z a : ℝ → ℝ) (hz : ContDiffOn ℝ 1 z I) (ha : ContinuousOn a I)
    (hapos : ∀ t ∈ I, 0 < a t)
    (σ : {τ : ℝ // τ = -1 ∨ τ = 1} → {s : ℝ // s = -1 ∨ s = 0 ∨ s = 1})
    (hsign : ∀ t ∈ interior I, ∀ τ, 0 < τ.val * z t → τ.val * z t < a t →
      Real.sign (τ.val * deriv z t) = (σ τ).val) :
    Convex ℝ {t ∈ I | z t = 0} := by
  let H := {t ∈ I | z t = 0}
  rw [convex_iff_ordConnected, ordConnected_iff]
  intro s hs v hv _ u hu
  have huI := hc.ordConnected.out hs.1 hv.1 hu
  refine ⟨huI, ?_⟩
  by_contra hzu
  -- Take the last zero before u and the first zero after u.
  have hH : IsCompact H := by
    obtain ⟨C, hC, heq⟩ :=
      continuousOn_iff_isClosed.mp hz.continuousOn {0} isClosed_singleton
    change IsCompact (I ∩ z ⁻¹' {0})
    rw [inter_comm, heq]
    exact hI.inter_left hC
  obtain ⟨l, hl⟩ := (hH.inter_right (isClosed_Icc (a := s) (b := u))).exists_isGreatest
    ⟨s, hs, le_rfl, hu.1⟩
  obtain ⟨r, hr⟩ := (hH.inter_right (isClosed_Icc (a := u) (b := v))).exists_isLeast
    ⟨v, hv, hu.2, le_rfl⟩
  have hlI := hl.1.1.1
  have hrI := hr.1.1.1
  have hzl := hl.1.1.2
  have hzr := hr.1.1.2
  have hlu : l < u := hl.1.2.2.lt_of_ne (fun e ↦ hzu (e ▸ hzl))
  have hur : u < r := hr.1.2.1.lt_of_ne (fun e ↦ hzu (e.symm ▸ hzr))
  have hsub : Icc l r ⊆ I := hc.ordConnected.out hlI hrI
  have hint : Ioo l r ⊆ interior I :=
    interior_maximal (Ioo_subset_Icc_self.trans hsub) isOpen_Ioo
  have hnz (t : ℝ) (ht : t ∈ Ioo l r) : z t ≠ 0 := by
    intro ht0
    have htH : t ∈ H := ⟨hsub (Ioo_subset_Icc_self ht), ht0⟩
    rcases le_total t u with h | h
    · exact ht.1.not_ge (hl.2 ⟨htH, hl.1.2.1.trans ht.1.le, h⟩)
    · exact ht.2.not_ge (hr.2 ⟨htH, h, ht.2.le.trans hr.1.2.2⟩)
  -- The intermediate value theorem fixes the sign on the open excursion.
  let τ : {t : ℝ // t = -1 ∨ t = 1} :=
    ⟨Real.sign (z u), Real.sign_apply_eq_of_ne_zero _ hzu⟩
  let f : ℝ → ℝ := fun t ↦ τ.val * z t
  have hfl : f l = 0 := by simp [f, hzl]
  have hfr : f r = 0 := by simp [f, hzr]
  have hfu : 0 < f u := by
    change 0 < Real.sign (z u) * z u
    rcases lt_or_gt_of_ne hzu with hn | hp
    · rw [Real.sign_of_neg hn, neg_one_mul]
      exact neg_pos.mpr hn
    · rwa [Real.sign_of_pos hp, one_mul]
  have hfc : ContinuousOn f I := continuousOn_const.mul hz.continuousOn
  have hpos : ∀ t ∈ Ioo l r, 0 < f t := by
    intro t ht
    by_contra! h
    obtain ⟨w, hw, hw0⟩ := isPreconnected_Ioo.intermediate_value ht ⟨hlu, hur⟩
      (hfc.mono (Ioo_subset_Icc_self.trans hsub)) (show (0 : ℝ) ∈ Icc (f t) (f u) from
        ⟨h, hfu.le⟩)
    exact (mul_ne_zero (mt Real.sign_eq_zero_iff.mp hzu) (hnz w hw)) hw0
  -- Continuity gives a common collar length at the two ends.
  have collar (x : ℝ) (hx : x ∈ I) (hf : f x = 0) :
      ∃ d > (0 : ℝ), ∀ t ∈ I, |t - x| < d → f t < a t := by
    have he : ∀ᶠ t in 𝓝[I] x, f t < a t :=
      (hfc x hx).tendsto.eventually_lt (ha x hx).tendsto (hf ▸ hapos x hx)
    obtain ⟨d, hd, hd'⟩ := Metric.mem_nhdsWithin_iff.mp he
    exact ⟨d, hd, fun t ht htx ↦ hd' ⟨Metric.mem_ball.mpr (by rwa [Real.dist_eq]), ht⟩⟩
  obtain ⟨dl, hdl, hleft⟩ := collar l hlI hfl
  obtain ⟨dr, hdr, hright⟩ := collar r hrI hfr
  obtain ⟨δ, hδ, hsmall⟩ := exists_between
    (lt_min (lt_min hdl hdr) (show 0 < (r - l) / 2 by linarith))
  obtain ⟨hδmin, hδlr⟩ := lt_min_iff.mp hsmall
  obtain ⟨hδl, hδr⟩ := lt_min_iff.mp hδmin
  -- Mean values near l and r give opposite derivative signs.
  have hfd (t : ℝ) (ht : t ∈ Ioo l r) : HasDerivAt f (τ.val * deriv z t) t :=
    (((hz.differentiableOn one_ne_zero).differentiableAt
      (mem_interior_iff_mem_nhds.mp (hint ht))).hasDerivAt).const_mul _
  have hld : l + δ ∈ Ioo l r := ⟨by linarith, by linarith⟩
  have hrd : r - δ ∈ Ioo l r := ⟨by linarith, by linarith⟩
  obtain ⟨p, hp, hep⟩ := exists_hasDerivAt_eq_slope f (fun t ↦ τ.val * deriv z t)
    hld.1 (hfc.mono (Icc_subset_Icc le_rfl hld.2.le |>.trans hsub))
    (fun t ht ↦ hfd t ⟨ht.1, ht.2.trans hld.2⟩)
  obtain ⟨q, hq, heq⟩ := exists_hasDerivAt_eq_slope f (fun t ↦ τ.val * deriv z t)
    hrd.2 (hfc.mono (Icc_subset_Icc hrd.1.le le_rfl |>.trans hsub))
    (fun t ht ↦ hfd t ⟨hrd.1.trans ht.1, ht.2⟩)
  have hp' : p ∈ Ioo l r := ⟨hp.1, hp.2.trans hld.2⟩
  have hq' : q ∈ Ioo l r := ⟨hrd.1.trans hq.1, hq.2⟩
  have hpz : 0 < τ.val * deriv z p := by
    rw [hep, hfl, sub_zero]
    exact div_pos (hpos _ hld) (sub_pos.mpr hld.1)
  have hqz : τ.val * deriv z q < 0 := by
    rw [heq, hfr, zero_sub]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (hpos _ hrd)) (sub_pos.mpr hrd.2)
  have hsp := hsign _ (hint hp') τ (hpos _ hp')
    (hleft p (interior_subset (hint hp')) (abs_lt.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩))
  have hsq := hsign _ (hint hq') τ (hpos _ hq')
    (hright q (interior_subset (hint hq')) (abs_lt.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩))
  rw [Real.sign_of_pos hpz] at hsp
  rw [Real.sign_of_neg hqz] at hsq
  linarith

#print axioms scalar_contact
end DefinableGradient
