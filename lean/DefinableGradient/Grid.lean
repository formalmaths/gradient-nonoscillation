module

public import DefinableGradient.TimeFilters
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Local estimates and diameter

Lemma 3.36 (lem:s3-grid). The grid indices in this proof run from
zero to n−1, so the starting level for index j is j times the mesh.
-/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Grid

variable {k : ℕ} {u : ℝ → Point k} {W : ℝ → ℝ}
  {J H D : Set ℝ} {𝓕 : Set (Set ℝ)} {Γ : Set (Point k)} {α δ τ c K : ℝ}

/-- Lemma 3.36, the compact set avoiding open exceptional balls. -/
def safe (K α : ℝ) (Γ : Set (Point k)) :=
  Metric.closedBall (0 : Point k) K ∩ ⋂ p ∈ Γ, {x | α ≤ dist x p}

/-- Lemma 3.36, the estimate on all subintervals after restriction. -/
def NoUp (W : ℝ → ℝ) (D : Set ℝ) (τ : ℝ) : Prop :=
  ∀ s t : ℝ, s ≤ t → Icc s t ⊆ D → W t - W s ≤ τ

/-- Lemma 3.36, the local estimate with a prescribed displacement radius. -/
def UniformStep (u : ℝ → Point k) (W : ℝ → ℝ) (D : Set ℝ)
    (S : Set (Point k)) (δ τ c : ℝ) : Prop :=
  ∀ s t : ℝ, s ≤ t → Icc s t ⊆ D → u s ∈ S →
    (∀ b ∈ Icc s t, dist (u b) (u s) ≤ δ) → W t - W s ≤ τ - c * dist (u t) (u s)

theorem distcont (hu : ContinuousOn u H) (w : Point k) :
    ContinuousOn (fun t ↦ dist (u t) w) H :=
  (continuous_id.dist (continuous_const (y := w))).comp_continuousOn hu

#print axioms distcont

/-- Lemma 3.36, finite subcover of the compact region and a common
filter restriction. A Lebesgue number gives the common displacement scale. -/
theorem uniform_step (h𝓕 : Time.IsTimeFilter J 𝓕) (hu : ContinuousOn u H)
    (ha : 0 < α)
    (hup : ∀ τ : ℝ, 0 < τ → ∃ D ∈ 𝓕, NoUp W (D ∩ H) τ)
    (hloc : ∀ w ∈ Metric.closedBall (0 : Point k) K \ Γ, ∃ r : ℝ, 0 < r ∧
      ∀ τ : ℝ, 0 < τ → ∃ D ∈ 𝓕, ∀ s t : ℝ, s ≤ t → Icc s t ⊆ D ∩ H →
      sSup ((fun b ↦ dist (u b) w) '' (Icc s t ∩ H)) < r →
      W t - W s ≤ τ - c * dist (u t) (u s)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ α ∧ ∀ τ : ℝ, 0 < τ → ∃ D ∈ 𝓕,
      NoUp W (D ∩ H) τ ∧ UniformStep u W (D ∩ H) (safe K α Γ) δ τ c := by
  classical
  let S := safe K α Γ
  have hc : IsCompact S := (isCompact_closedBall _ _).inter_right (isClosed_biInter
    fun _ _ ↦ isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hd (w : S) : w.val ∈ Metric.closedBall (0 : Point k) K \ Γ := by
    refine ⟨w.property.1, fun hw ↦ ?_⟩
    have h : α ≤ dist w.val w.val := mem_iInter₂.mp w.property.2 w.val hw
    exact ha.not_ge (by simpa using h)
  choose r hr hest using fun w : S ↦ hloc w.val (hd w)
  let B := fun w : S ↦ Metric.ball w.val (r w)
  have cover : S ⊆ ⋃ w, B w := fun w hw ↦
    mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (hr _)⟩
  obtain ⟨P, hP⟩ := hc.elim_finite_subcover B (fun _ ↦ Metric.isOpen_ball) cover
  have cov : S ⊆ ⋃ w : P, B w.val := by
    intro w hw
    obtain ⟨z, hz, h⟩ := mem_iUnion₂.mp (hP hw)
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, h⟩
  obtain ⟨ρ, hρ, hball⟩ := lebesgue_number_lemma_of_metric hc
    (fun _ ↦ Metric.isOpen_ball) cov
  refine ⟨min α (ρ / 2), lt_min ha (by positivity), min_le_left _ _, ?_⟩
  intro τ hτ
  choose V hv hV using fun w ↦ hest w τ hτ
  obtain ⟨G, hg, hg'⟩ := hup τ hτ
  obtain ⟨D, hd, hDG, hDV⟩ := h𝓕.restrictFinite hg V hv P
  refine ⟨D, hd, fun s t hst hI ↦ hg' s t hst
    (hI.trans (fun _ hx ↦ ⟨hDG hx.1, hx.2⟩)), ?_⟩
  intro s t hst hI hs hdisp
  obtain ⟨w, hw⟩ := hball (u s) hs
  apply hV w.val s t hst (hI.trans (fun _ hx ↦ ⟨hDV _ w.property hx.1, hx.2⟩))
  have hIH : Icc s t ⊆ H := hI.trans inter_subset_right
  rw [inter_eq_left.mpr hIH]
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst)
    (distcont (hu.mono hIH) w.val.val)
  have hb' : u b ∈ B w.val := hw (Metric.mem_ball.mpr
    ((hdisp b hb).trans_lt ((min_le_right _ _).trans_lt (by linarith))))
  refine lt_of_le_of_lt (csSup_le ((nonempty_Icc.mpr hst).image _) ?_)
    (Metric.mem_ball.mp hb')
  rintro _ ⟨v, hv, rfl⟩
  exact hmax hv

/-- Lemma 3.36, the first hit of a level by a continuous scalar function. -/
theorem first_hit {s t : ℝ} (hst : s ≤ t) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc s t))
    (a : ℝ) (ha : a ∈ Icc (f s) (f t)) :
    ∃ b ∈ Icc s t, f b = a ∧ ∀ r ∈ Icc s b, f r ≤ a := by
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hst hf ha
  have hc : IsCompact (Icc s t ∩ f ⁻¹' {a}) :=
    isCompact_Icc.of_isClosed_subset
      (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨b, hb, hmin⟩ := hc.exists_isLeast ⟨x, hx, he⟩
  refine ⟨b, hb.1, hb.2, ?_⟩
  intro r hr
  by_contra! h
  obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc hr.1
    (hf.mono (Icc_subset_Icc_right (hr.2.trans hb.1.2)))
    (show a ∈ Icc (f s) (f r) from ⟨ha.1, h.le⟩)
  have hbv : b ≤ v := hmin ⟨⟨hv.1, hv.2.trans (hr.2.trans hb.1.2)⟩, hv'⟩
  have hrb : r = b := le_antisymm hr.2 (hbv.trans hv.2)
  exact h.ne (hrb ▸ (show f b = a from hb.2)).symm

#print axioms safe
#print axioms NoUp
#print axioms UniformStep
#print axioms uniform_step
#print axioms first_hit

/-- Lemma 3.36, at most 2α plus one mesh unit is lost to one exceptional radius. -/
theorem one_loss {n : ℕ} (b : ℝ) (ha : 0 < α) (hd : 0 < δ) :
    (((Finset.range n).filter (fun j : ℕ ↦ |(j : ℝ) * δ - b| < α)).card : ℝ) * δ ≤
      2 * α + δ := by
  let T := (Finset.range n).filter (fun j : ℕ ↦ |(j : ℝ) * δ - b| < α)
  change (T.card : ℝ) * δ ≤ _
  by_cases h : T.Nonempty
  · let l := T.min' h
    let r := T.max' h
    have hl := T.min'_mem h
    have hr := T.max'_mem h
    have hl' : -α < l * δ - b := (abs_lt.mp (Finset.mem_filter.mp hl).2).1
    have hr' : r * δ - b < α := (abs_lt.mp (Finset.mem_filter.mp hr).2).2
    have hsub : T ⊆ Finset.Icc l r :=
      fun i hi ↦ Finset.mem_Icc.mpr ⟨T.min'_le i hi, T.le_max' i hi⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc
    have hlr : l ≤ r := T.min'_le _ hr
    have hc' : (T.card : ℝ) + l ≤ r + 1 := by
      exact_mod_cast (show T.card + l ≤ r + 1 by omega)
    linarith [mul_le_mul_of_nonneg_right hc' hd.le]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity

/-- Lemma 3.36, equation s3-grid-loss. The retained indices have starting
radii separated from every exceptional radius. -/
theorem grid_loss (G : Finset (Point k)) (x : Point k) (n : ℕ)
    (ha : 0 < α) (hd : 0 < δ) (hda : δ ≤ α) :
    ∃ R ⊆ Finset.range n,
      (∀ j ∈ R, ∀ p ∈ G, α ≤ |(j : ℝ) * δ - dist p x|) ∧
      (n : ℝ) * δ - R.card * δ ≤ 3 * α * G.card := by
  classical
  let B := fun p ↦ (Finset.range n).filter (fun j : ℕ ↦ |(j : ℝ) * δ - dist p x| < α)
  let Q := G.biUnion B
  have hsub : Q ⊆ Finset.range n := by
    intro j hj
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hj
    exact (Finset.mem_filter.mp hp).1
  refine ⟨Finset.range n \ Q, Finset.sdiff_subset, ?_, ?_⟩
  · intro j hj p hp
    obtain ⟨hjn, hQ⟩ := Finset.mem_sdiff.mp hj
    exact le_of_not_gt fun h ↦ hQ (Finset.mem_biUnion.mpr
      ⟨p, hp, Finset.mem_filter.mpr ⟨hjn, h⟩⟩)
  · have hc := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_range] at hc
    have hc' : (((Finset.range n \ Q).card : ℝ) + Q.card) = n := by exact_mod_cast hc
    have hq : (Q.card : ℝ) ≤ ∑ p ∈ G, ((B p).card : ℝ) := by
      exact_mod_cast (show Q.card ≤ ∑ p ∈ G, (B p).card from Finset.card_biUnion_le)
    calc
      _ = (Q.card : ℝ) * δ := by linarith [congrArg (fun r : ℝ ↦ r * δ) hc']
      _ ≤ (∑ p ∈ G, ((B p).card : ℝ)) * δ := mul_le_mul_of_nonneg_right hq hd.le
      _ ≤ ∑ _p ∈ G, 3 * α := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun p _ ↦ (one_loss (dist p x) ha hd).trans (by linarith)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

#print axioms one_loss
#print axioms grid_loss

/-- Lemma 3.36, equations s3-grid-crossing. Stop first at displacement δ
and use the upward bound on the remainder of the crossing. -/
theorem crossing {s t : ℝ} (hst : s ≤ t) (hI : Icc s t ⊆ D)
    (hu : ContinuousOn u D) (hd : 0 < δ) (hup : NoUp W D τ)
    (hloc : UniformStep u W D (safe K α Γ) δ τ c)
    (hs : u s ∈ safe K α Γ) (hdist : δ ≤ dist (u t) (u s)) :
    W t - W s ≤ 2 * τ - c * δ := by
  obtain ⟨a, ha, he, hmax⟩ := first_hit hst _ (distcont (hu.mono hI) (u s)) δ
    ⟨by simpa using hd.le, hdist⟩
  have h1 := hloc s a ha.1 ((Icc_subset_Icc_right ha.2).trans hI) hs hmax
  have h2 := hup a t ha.2 ((Icc_subset_Icc_left ha.1).trans hI)
  rw [he] at h1
  linarith

/-- Lemma 3.36, equation s3-grid-sum, for any two ordered times on the block.
The retained level crossings contribute a displacement of one mesh unit each. -/
theorem grid_sum {s t σ θ : ℝ} {n : ℕ} (hI : Icc s t ⊆ D)
    (hs : s ≤ σ) (hst : σ ≤ θ) (ht : θ ≤ t)
    (hu : ContinuousOn u D) (hball : MapsTo u D (Metric.closedBall 0 K))
    (hd : 0 < δ) (htau : 0 < τ) (hup : NoUp W D τ)
    (hloc : UniformStep u W D (safe K α Γ) δ τ c)
    (hn : (n : ℝ) * δ ≤ dist (u θ) (u σ))
    (R : Finset ℕ) (hR : R ⊆ Finset.range n)
    (hgood : ∀ j ∈ R, ∀ p ∈ Γ, α ≤ |(j : ℝ) * δ - dist p (u σ)|) :
    W t - W s ≤ (2 * n + 2 : ℝ) * τ - c * R.card * δ := by
  have hsub : Icc σ θ ⊆ D := (Icc_subset_Icc hs ht).trans hI
  let f := fun r ↦ dist (u r) (u σ)
  have hits (j : ℕ) (hj : j ≤ n) :=
    first_hit hst f (distcont (hu.mono hsub) (u σ)) (j * δ)
      (show (j : ℝ) * δ ∈ Icc (f σ) (f θ) from
        ⟨by simp only [f, dist_self]; positivity,
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hd.le).trans hn⟩)
  choose! b hb he hmax using hits
  have step (j : ℕ) (hj : j ∈ Finset.range n) :
      W (b (j + 1)) - W (b j) ≤ 2 * τ - (if j ∈ R then c * δ else 0) := by
    have hjn := Finset.mem_range.mp hj
    have h1 := hb j hjn.le
    have h2 := hb (j + 1) hjn
    have hdiff : f (b (j + 1)) - f (b j) = δ := by
      rw [he _ hjn, he _ hjn.le, Nat.cast_succ]
      ring
    have hlt : b j < b (j + 1) := by
      by_contra! h
      linarith [hmax j hjn.le _ ⟨h2.1, h⟩, he j hjn.le]
    have hseg : Icc (b j) (b (j + 1)) ⊆ D := (Icc_subset_Icc h1.1 h2.2).trans hsub
    by_cases hr : j ∈ R
    · simp only [hr, ↓reduceIte]
      have hsafe : u (b j) ∈ safe K α Γ := by
        refine ⟨hball (hsub h1), mem_iInter₂.mpr ?_⟩
        intro p hp
        have h := hgood j hr p hp
        rw [← he j hjn.le] at h
        exact h.trans (abs_dist_sub_le _ _ _)
      refine crossing hlt.le hseg hu hd hup hloc hsafe ?_
      exact hdiff.ge.trans ((le_abs_self _).trans (abs_dist_sub_le _ _ _))
    · simp only [hr, ↓reduceIte]
      linarith [hup _ _ hlt.le hseg]
  have hsum := Finset.sum_le_sum step
  rw [Finset.sum_range_sub (fun j ↦ W (b j)), Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hR,
    Finset.sum_const, nsmul_eq_mul] at hsum
  have hb0 := hb 0 (Nat.zero_le n)
  have hbn := hb n le_rfl
  have hleft := hup _ _ (hs.trans hb0.1) ((Icc_subset_Icc_right (hb0.2.trans ht)).trans hI)
  have hright := hup _ _ (hbn.2.trans ht) ((Icc_subset_Icc_left (hs.trans hbn.1)).trans hI)
  linarith

#print axioms crossing
#print axioms grid_sum

/-- Lemma 3.36, choose two time-ordered points realizing the diameter. -/
theorem diameter_times {E : Type} [PseudoMetricSpace E] {u : ℝ → E}
    {s t : ℝ} (hst : s ≤ t) (hu : ContinuousOn u (Icc s t)) :
    ∃ σ ∈ Icc s t, ∃ θ ∈ Icc s t, σ ≤ θ ∧
      Metric.diam (u '' Icc s t) ≤ dist (u θ) (u σ) := by
  have hc := isCompact_Icc.image_of_continuousOn hu
  have hn := (nonempty_Icc.mpr hst).image u
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hmax⟩ := (hc.prod hc).exists_isMaxOn (hn.prod hn)
    (continuous_fst.dist continuous_snd).continuousOn
  have hd : Metric.diam (u '' Icc s t) ≤ dist x y :=
    Metric.diam_le_of_forall_dist_le dist_nonneg fun a ha b hb ↦
      hmax (show (a, b) ∈ (u '' Icc s t) ×ˢ (u '' Icc s t) from ⟨ha, hb⟩)
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  rcases le_total a b with h | h
  · exact ⟨a, ha, b, hb, h, by rwa [dist_comm]⟩
  · exact ⟨b, hb, a, ha, h, hd⟩

/-- Lemma 3.36, final grid and loss estimates after the uniform restriction. -/
theorem diameter_estimate {s t ε : ℝ} {L : ℕ} (hst : s ≤ t) (hI : Icc s t ⊆ D)
    (hu : ContinuousOn u D) (hball : MapsTo u D (Metric.closedBall 0 K))
    (hf : Γ.Finite) (ha : 0 < α) (hd : 0 < δ) (hda : δ ≤ α)
    (hc : 0 < c) (htau : 0 < τ) (hup : NoUp W D τ)
    (hloc : UniformStep u W D (safe K α Γ) δ τ c)
    (hl : 2 * K / δ ≤ L) (ht : (2 * L + 2 : ℝ) * τ = ε / 2)
    (he : α * (2 * c * (1 + 4 * hf.toFinset.card)) = ε) :
    W t - W s ≤ ε - c * Metric.diam (u '' Icc s t) := by
  obtain ⟨σ, hs, θ, hθ, hσθ, hdiam⟩ := diameter_times hst (hu.mono hI)
  let l := dist (u θ) (u σ)
  let n := ⌊l / δ⌋₊
  have hnn : 0 ≤ l := dist_nonneg
  have hle : l ≤ 2 * K := by
    have hbound (b : ℝ) (hb : b ∈ Icc s t) : ‖u b‖ ≤ K := by
      simpa using Metric.mem_closedBall.mp (hball (hI hb))
    exact (dist_le_norm_add_norm _ _).trans (by linarith [hbound θ hθ, hbound σ hs])
  have hn : n ≤ L :=
    Nat.floor_le_of_le ((div_le_div_of_nonneg_right hle hd.le).trans hl)
  have hn' : (n : ℝ) * δ ≤ l := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
  have hn'' : l < ((n : ℝ) + 1) * δ := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  obtain ⟨R, hR, hg, hloss⟩ := grid_loss hf.toFinset (u σ) n ha hd hda
  have hsum := grid_sum hI hs.1 hσθ hθ.2 hu hball hd htau hup hloc hn' R hR
    (fun j hj p hp ↦ hg j hj p (hf.mem_toFinset.mpr hp))
  have hcost : c * (l - R.card * δ) ≤ ε / 2 := by
    have hsmall : l - R.card * δ ≤ α * (1 + 4 * hf.toFinset.card) := by
      linarith [show 0 ≤ α * hf.toFinset.card by positivity]
    linarith [mul_le_mul_of_nonneg_left hsmall hc.le]
  have ht' : (2 * n + 2 : ℝ) * τ ≤ ε / 2 := by
    rw [← ht]
    exact mul_le_mul_of_nonneg_right (by gcongr) htau.le
  change Metric.diam (u '' Icc s t) ≤ l at hdiam
  linarith [mul_le_mul_of_nonneg_left hdiam hc.le]

/-- Lemma 3.36 (lem:s3-grid). Passage from local estimates to a diameter estimate.
The full time filter structure includes the nonempty open interval conditions. -/
theorem local_to_diameter (k : ℕ+) (K c : ℝ) (_hK : 0 < K) (hc : 0 < c)
    (Γ : Set (Point k)) (_hΓ : Γ ⊆ Metric.closedBall 0 K) (hf : Γ.Finite)
    (J : Set ℝ) (𝓕 : Set (Set ℝ)) (h𝓕 : Time.IsTimeFilter J 𝓕) (H : Set ℝ) (_hH : H ⊆ J)
    (u : ℝ → Point k) (hu : ContinuousOn u H) (hball : MapsTo u H (Metric.closedBall 0 K))
    (W : ℝ → ℝ)
    (hup : ∀ τ : ℝ, 0 < τ → ∃ D ∈ 𝓕, ∀ s ∈ H, ∀ t ∈ H ∩ Ici s,
      Icc s t ⊆ D ∩ H → W t - W s ≤ τ)
    (hloc : ∀ w ∈ Metric.closedBall (0 : Point k) K \ Γ, ∃ r : ℝ, 0 < r ∧
      ∀ τ : ℝ, 0 < τ → ∃ D ∈ 𝓕, ∀ s ∈ H, ∀ t ∈ H ∩ Ici s,
      Icc s t ⊆ D ∩ H →
      sSup ((fun b ↦ ‖u b - w‖) '' (Icc s t ∩ H)) < r →
      W t - W s ≤ τ - c * ‖u t - u s‖) :
    ∀ ε : ℝ, 0 < ε → ∃ D ∈ 𝓕, ∀ s ∈ H, ∀ t ∈ H, s ≤ t →
      Icc s t ⊆ D ∩ H → W t - W s ≤ ε - c * Metric.diam (u '' Icc s t) := by
  intro ε hε
  let α := ε / (2 * c * (1 + 4 * hf.toFinset.card))
  have ha : 0 < α := by unfold α; positivity
  have hupp : ∀ τ : ℝ, 0 < τ → ∃ D ∈ 𝓕, NoUp W (D ∩ H) τ := by
    intro τ hτ
    obtain ⟨D, hd, hh⟩ := hup τ hτ
    exact ⟨D, hd, fun s t hst hI ↦ hh s (hI (left_mem_Icc.mpr hst)).2 t
      ⟨(hI (right_mem_Icc.mpr hst)).2, hst⟩ hI⟩
  obtain ⟨δ, hd, hda, hstep⟩ := uniform_step (K := K) (Γ := Γ) (c := c) h𝓕 hu ha hupp
    (by
      intro w hw
      obtain ⟨r, hr, htest⟩ := hloc w hw
      refine ⟨r, hr, ?_⟩
      intro τ hτ
      obtain ⟨D, hD, h⟩ := htest τ hτ
      refine ⟨D, hD, ?_⟩
      intro s t hst hI
      simp only [dist_eq_norm]
      exact h s (hI (left_mem_Icc.mpr hst)).2 t
        ⟨(hI (right_mem_Icc.mpr hst)).2, hst⟩ hI)
  let L := ⌈2 * K / δ⌉₊
  let τ := ε / (4 * L + 4)
  have ht : 0 < τ := by unfold τ; positivity
  obtain ⟨D, hD, hno, hcost⟩ := hstep τ ht
  refine ⟨D, hD, ?_⟩
  intro s _ t _ hst hI
  refine diameter_estimate (L := L) hst hI (hu.mono inter_subset_right)
    (hball.mono_left inter_subset_right) hf ha hd hda hc ht hno hcost (Nat.le_ceil _) ?_ ?_
  · have he : τ * (4 * L + 4) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  · exact div_mul_cancel₀ _ (by positivity)

#print axioms diameter_times
#print axioms diameter_estimate
#print axioms local_to_diameter

end DefinableGradient.Grid
