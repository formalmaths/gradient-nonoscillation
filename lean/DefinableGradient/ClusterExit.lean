module

public import DefinableGradient.OpenDomains
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# From a local speed estimate to convergence at a cluster point

Lemma 7.2 (lem:open-cluster). A continuous primitive controls displacement
by comparison of right derivatives. At zero energy gap the gap stays zero
to the right and the trajectory is stationary. The final first-exit argument
follows the paper.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient
namespace Cluster

variable {n : ℕ+} {J : Set ℝ} {θ : ℝ → Point n} {p : Point n} {R : ℝ}
    {g : ℝ → ℝ} {b : ℝ} {B : ℝ → ℝ}

/-- Lemma 7.2 (lem:open-cluster), eq:cluster-speed. At a vanishing gap the
comparison primitive is locally constant to the right. -/
theorem stationary_budget (hJ : IsOpen J) (hgmono : AntitoneOn g J)
    (hgn : ∀ t ∈ J, 0 ≤ g t) (h0 : B 0 = 0) {x : ℝ} (hx : x ∈ J) (he : g x = 0) :
    HasDerivWithinAt (B ∘ g) 0 (Ici x) x := by
  refine (hasDerivWithinAt_const x (Ici x) (0 : ℝ)).congr_of_eventuallyEq ?_ (by
    simp only [Function.comp_apply, he, h0])
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hJ.mem_nhds hx), self_mem_nhdsWithin] with y hy hxy
  have hy0 : g y = 0 := le_antisymm ((hgmono hx hy hxy).trans_eq he) (hgn y hy)
  exact (congrArg B hy0).trans h0

/-- Lemma 7.2 (lem:open-cluster), eq:cluster-distance. Alternative proof of the
distance estimate using the vector mean value inequality with a variable scalar
boundary. This allows the primitive to be merely right-continuous at zero. -/
theorem budget_bound (hθ : ContDiffOn ℝ 1 θ J) (hgmono : AntitoneOn g J)
    (hgc : ContDiffOn ℝ 1 g J) (hgn : ∀ t ∈ J, 0 ≤ g t) (hconn : J.OrdConnected)
    (hJ : IsOpen J) (hB : ContinuousWithinAt B (Ici 0) 0) (h0 : B 0 = 0)
    (hspeed : ∀ t ∈ J, θ t ∈ Metric.ball p R → g t ∈ Ioo 0 b →
      ∃ v : ℝ, HasDerivAt (B ∘ g) v t ∧ ‖deriv θ t‖ ≤ -v)
    (hstationary : ∀ t ∈ J, g t = 0 → deriv θ t = 0)
    (hpos : ∀ u ∈ Ico 0 b, 0 ≤ B u) :
    ∀ s ∈ J, ∀ t ∈ J, s < t → g s < b → MapsTo θ (Icc s t) (Metric.ball p R) →
      ‖θ t - θ s‖ ≤ B (g s) := by
  intro s hs t ht hst hsmall hball
  have hseg := hconn.out hs ht
  have hlt (x : ℝ) (hx : x ∈ Icc s t) : g x < b :=
    (hgmono hs (hseg hx) hx.1).trans_lt hsmall
  have hcomp : ContinuousOn (B ∘ g) (Icc s t) := by
    intro x hx
    rcases (hgn x (hseg hx)).eq_or_lt with he | hp
    · exact hB.comp_of_eq (hgc.continuousOn.mono hseg x hx)
        (fun y hy ↦ hgn y (hseg hy)) he.symm
    · obtain ⟨v, hv, _⟩ := hspeed x (hseg hx) (hball hx) ⟨hp, hlt x hx⟩
      exact hv.continuousAt.continuousWithinAt
  have hright (x : ℝ) (hx : x ∈ Ico s t) :
      ∃ v : ℝ, HasDerivWithinAt (B ∘ g) v (Ici x) x ∧ ‖deriv θ x‖ ≤ -v := by
    have hmem := Ico_subset_Icc_self hx
    rcases (hgn x (hseg hmem)).eq_or_lt with he | hp
    · exact ⟨0, stationary_budget hJ hgmono hgn h0 (hseg hmem) he.symm,
        by simp only [hstationary x (hseg hmem) he.symm, norm_zero, neg_zero, le_refl]⟩
    · obtain ⟨v, hv, hl⟩ := hspeed x (hseg hmem) (hball hmem) ⟨hp, hlt x hmem⟩
      exact ⟨v, hv.hasDerivWithinAt, hl⟩
  choose! v hv hv' using hright
  have hder (x : ℝ) (hx : x ∈ Ico s t) :
      HasDerivWithinAt (fun u ↦ θ u - θ s) (deriv θ x) (Ici x) x := by
    have hmem := hseg (Ico_subset_Icc_self hx)
    have hd := ((hθ.differentiableOn one_ne_zero) _ hmem).differentiableAt (hJ.mem_nhds hmem)
    exact (hd.hasDerivAt.sub_const _).hasDerivWithinAt
  have hl : ‖θ t - θ s‖ ≤ B (g s) - B (g t) :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (f := fun u ↦ θ u - θ s) (f' := deriv θ)
      (B := fun u ↦ B (g s) - (B ∘ g) u) (B' := fun u ↦ -v u)
      ((hθ.continuousOn.mono hseg).sub continuousOn_const) hder (by simp)
      (continuousOn_const.sub hcomp) (fun x hx ↦ (hv x hx).const_sub _) hv'
      (right_mem_Icc.mpr hst.le)
  exact hl.trans (sub_le_self _ (hpos _ ⟨hgn t ht, hlt _ (right_mem_Icc.mpr hst.le)⟩))

#print axioms stationary_budget
#print axioms budget_bound


/-- Lemma 7.2 (lem:open-cluster), eq:cluster-entry. Choose a late time with
small gap and with the sum of the distance and the remaining budget below ε. -/
theorem budget_entry (hJ : IsOpen J)
    (hlim : LowerLimitZero J 1 (fun t ↦ ‖θ t - p‖)) (hgn : ∀ t ∈ J, 0 ≤ g t)
    (hg : RightLimitZero J g) (hb : 0 < b) (hB : ContinuousWithinAt B (Ici 0) 0)
    (h0 : B 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ J, g s < b ∧ ‖θ s - p‖ < ε ∧ ‖θ s - p‖ + B (g s) < ε := by
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.mp hB (ε / 2) (half_pos hε)
  obtain ⟨u, hu, hsmall⟩ := hg _ (lt_min hb hδ)
  unfold LowerLimitZero at hlim
  rw [hJ.interior_eq] at hlim
  obtain ⟨s, hs, hsu, hdist⟩ := hlim _ (half_pos hε) u hu
  rw [one_mul] at hsu
  obtain ⟨hsb, hsδ⟩ := lt_min_iff.mp (hsmall s hs (sub_pos.mp hsu))
  have hne : dist (g s) 0 < δ := by rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hgn s hs)]
  have hc := hnear (show g s ∈ Ici 0 from hgn s hs) hne
  rw [Real.dist_eq, h0, sub_zero] at hc
  exact ⟨s, hs, hsb, hdist.trans (half_lt_self hε), by linarith [le_abs_self (B (g s))]⟩

/-- Lemma 7.2 (lem:open-cluster). The earliest time in the compact superlevel
attains ε by the intermediate value theorem. It maximizes the radius so far. -/
theorem first_exit {s t ε : ℝ} {f : ℝ → ℝ} (hst : s < t) (hf : ContinuousOn f (Icc s t))
    (hs : f s < ε) (ht : ε ≤ f t) :
    ∃ τ ∈ Ioc s t, f τ = ε ∧ ∀ r ∈ Icc s τ, f r ≤ ε := by
  let E := Icc s t ∩ f ⁻¹' Ici ε
  have hk : IsCompact E := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  have hne : E.Nonempty := ⟨t, right_mem_Icc.mpr hst.le, ht⟩
  obtain ⟨τ, hτ, hmin⟩ := hk.exists_isMinOn hne continuousOn_id
  have hτle : ε ≤ f τ := hτ.2
  have hsτ : s < τ := hτ.1.1.lt_of_ne (by rintro rfl; exact hs.not_ge hτle)
  have hseg : Icc s τ ⊆ Icc s t := Icc_subset_Icc_right hτ.1.2
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc hsτ.le (hf.mono hseg)
    (show ε ∈ Icc (f s) (f τ) from ⟨hs.le, hτle⟩)
  have hτr : τ ≤ r := hmin (show r ∈ E from ⟨hseg hr, he.ge⟩)
  have hτε : f τ = ε := by rwa [le_antisymm hτr hr.2]
  refine ⟨τ, ⟨hsτ, hτ.1.2⟩, hτε, ?_⟩
  intro x hx
  by_contra! hgt
  have hτx : τ ≤ x := hmin (show x ∈ E from ⟨hseg hx, hgt.le⟩)
  rw [le_antisymm hx.2 hτx, hτε] at hgt
  exact lt_irrefl _ hgt

/-- Lemma 7.2 (lem:open-cluster), final implication of eq:cluster-distance
and eq:cluster-entry. A first exit from the small ball contradicts the bound. -/
theorem of_budget (hR : 0 < R) (hJ : IsOpen J) (hconn : J.OrdConnected)
    (hc : ContinuousOn θ J) (hlim : LowerLimitZero J 1 (fun t ↦ ‖θ t - p‖))
    (hgn : ∀ t ∈ J, 0 ≤ g t) (hg : RightLimitZero J g) (hb : 0 < b)
    (hB : ContinuousWithinAt B (Ici 0) 0) (h0 : B 0 = 0)
    (hbound : ∀ s ∈ J, ∀ t ∈ J, s < t → g s < b →
      MapsTo θ (Icc s t) (Metric.ball p R) → ‖θ t - θ s‖ ≤ B (g s)) :
    RightLimitZero J (fun t ↦ ‖θ t - p‖) := by
  intro δ hδ
  obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min hR hδ)
  obtain ⟨hεR, hεδ⟩ := lt_min_iff.mp hε'
  obtain ⟨s, hs, hsb, hse, hsum⟩ := budget_entry hJ hlim hgn hg hb hB h0 hε
  refine ⟨s, hs, ?_⟩
  intro t ht hst
  apply lt_trans _ hεδ
  by_contra! hlarge
  have hseg := hconn.out hs ht
  have hcont : ContinuousOn (fun x ↦ ‖θ x - p‖) (Icc s t) :=
    ((hc.mono hseg).sub continuousOn_const).norm
  obtain ⟨τ, hτ, hτε, hmax⟩ := first_exit hst hcont hse hlarge
  have hball : MapsTo θ (Icc s τ) (Metric.ball p R) := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hmax x hx).trans_lt hεR
  have hd := hbound s hs τ (hseg ⟨hτ.1.le, hτ.2⟩) hτ.1 hsb hball
  have htri : ‖θ τ - p‖ ≤ ‖θ τ - θ s‖ + ‖θ s - p‖ := by
    simpa only [dist_eq_norm] using dist_triangle (θ τ) (θ s) p
  change ‖θ τ - p‖ = ε at hτε
  linarith

#print axioms budget_entry
#print axioms first_exit
#print axioms of_budget

end Cluster
end DefinableGradient
