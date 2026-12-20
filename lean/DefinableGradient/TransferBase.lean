module

public import DefinableGradient.InverseGraph
public import DefinableGradient.Frontier
import DefinableGradient.DimensionOriginal
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith

/-! # Distance and transfer of tests in Lemma 2.47 -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.NormalChart
open Time Formula Minimum OMinimal

namespace TransferBase
variable {𝓢 : OMinimal} {m : ℕ} {U : Set (Point m)}

/-- Lemma 2.47 (nri:s2:chart), lower bounds on the capped distance. -/
theorem le_cap (U : Set (Point m)) (u : Point m) (r : ℝ) :
    r ≤ cappedDistance U u ↔ r ≤ 1 ∧ ∀ v ∈ Uᶜ, r ≤ ‖u - v‖ := by
  let A := ({1} : Set ℝ) ∪ (fun v ↦ ‖u - v‖) '' Uᶜ
  have hb : BddBelow A := by
    refine ⟨0, ?_⟩
    rintro x (hx | ⟨v, _, rfl⟩)
    · exact (mem_singleton_iff.mp hx).symm ▸ zero_le_one
    · exact norm_nonneg _
  constructor
  · intro h
    exact ⟨h.trans (csInf_le hb (Or.inl rfl)), fun v hv ↦
      h.trans (csInf_le hb (Or.inr ⟨v, hv, rfl⟩))⟩
  · rintro ⟨h1, h⟩
    apply le_csInf (show A.Nonempty from ⟨1, Or.inl rfl⟩)
    rintro x (hx | ⟨v, hv, rfl⟩)
    · exact h1.trans_eq (mem_singleton_iff.mp hx).symm
    · exact h v hv

/-- Lemma 2.47 (nri:s2:chart), Lipschitz estimate by the triangle inequality. -/
theorem cap_lipschitz (U : Set (Point m)) (u v : Point m) :
    |cappedDistance U u - cappedDistance U v| ≤ ‖u - v‖ := by
  have h (x y : Point m) : cappedDistance U x - ‖x - y‖ ≤ cappedDistance U y := by
    have h₁ := (le_cap U x _).mp le_rfl
    refine (le_cap U y _).mpr ⟨(sub_le_self _ (norm_nonneg _)).trans h₁.1, fun z hz ↦ ?_⟩
    exact sub_le_iff_le_add'.mpr ((h₁.2 z hz).trans (norm_sub_le_norm_sub_add_norm_sub x y z))
  rw [abs_le]
  have hv := h v u
  rw [norm_sub_rev] at hv
  constructor <;> linarith [h u v]

/-- Lemma 2.47 (nri:s2:chart), the positive locus of the capped distance. -/
theorem cap_domain (ho : IsOpen U) : U = {u | 0 < cappedDistance U u} := by
  ext u
  constructor
  · intro hu
    obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp ho u hu
    refine (lt_min zero_lt_one hr).trans_le ((le_cap U u _).mpr
      ⟨min_le_left _ _, fun v hv ↦ (min_le_right _ _).trans (le_of_not_gt ?_)⟩)
    exact fun h ↦ hv (hs (Metric.mem_ball.mpr (by rwa [dist_comm, dist_eq_norm])))
  · intro hp
    by_contra h
    have hn := ((le_cap U u _).mp le_rfl).2 u h
    rw [sub_self, norm_zero] at hn
    exact hp.not_ge hn

/-- Lemma 2.47 (nri:s2:chart), definable inequalities with the capped distance. -/
theorem cap_test (hu : 𝓢.DefSet U) {d : ℕ} (hd : 0 < d)
    {x : Point d → Point m} {r : Point d → ℝ} (hx : Tuple x) (hr : Term r) :
    Test 𝓢 (fun t ↦ r t ≤ cappedDistance U (x t)) := by
  by_cases hm : 0 < m
  · have ht : Test 𝓢 (fun t ↦ ∀ v ∈ Uᶜ, ¬ ‖x t - v‖ < r t) := by
      apply all_points hd hm
      exact both ((second d m).mem (Nat.add_pos_left hd _) hm (𝓢.complement hu))
        (InverseGraph.norm_lt_test (hr.lift m) ((hx.lift m).sub (second d m)) 𝓢).neg
    apply iff_test ((hr.le (Formula.const 1) 𝓢).conj ht)
    intro t
    simp only [le_cap, not_lt]
  · obtain rfl : m = 0 := by omega
    apply iff_test (hr.le (Formula.const (cappedDistance U 0)) 𝓢)
    intro t
    rw [Subsingleton.elim (x t) (0 : Point 0)]

/-- Lemma 2.47 (nri:s2:chart), a lower bound equal to the greatest lower bound. -/
theorem cap_def (hu : 𝓢.DefSet U) : 𝓢.DefScalar univ (cappedDistance U) := by
  apply scalar_of_test
  have hk := Nat.succ_pos m
  have hx := first m 1
  have hr := second m 1 0
  have ht : Test 𝓢 (fun t ↦ ∀ r : ℝ, r ≤ cappedDistance U (fstCoord m 1 t) →
      r ≤ last m 1 t 0) := by
    apply all_reals hk
    have hs := second (m + 1) 1 0
    exact both (cap_test hu (Nat.succ_pos _) (hx.lift 1) hs) (hs.le (hr.lift 1) 𝓢)
  apply iff_test ((cap_test hu hk hx hr).conj ht)
  intro t
  exact ⟨fun h ↦ ⟨mem_univ _, le_antisymm h.1 (h.2 _ le_rfl)⟩,
    fun h ↦ ⟨h.2.le, fun _ h' ↦ h'.trans h.2.ge⟩⟩

/-- Lemma 2.47 (nri:s2:chart), the segment between points with distinct
test results meets the frontier. -/
theorem crossing {u v : Point m} (h : ¬(u ∈ U ↔ v ∈ U)) :
    ∃ z ∈ frontier U, dist u z ≤ dist u v := by
  have hi : (segment ℝ u v ∩ frontier U).Nonempty := by
    by_contra hn
    have hcov : segment ℝ u v ⊆ interior U ∪ interior Uᶜ := by
      rw [← compl_frontier_eq_union_interior]
      exact fun z hz hf ↦ hn ⟨z, hz, hf⟩
    have hdis : Disjoint (interior U) (interior Uᶜ) :=
      disjoint_compl_right.mono interior_subset interior_subset
    have hcon : IsPreconnected (segment ℝ u v) := (convex_segment _ _).isPreconnected
    apply h
    rcases hcon.subset_or_subset isOpen_interior isOpen_interior hdis hcov with h' | h'
    · exact ⟨fun _ ↦ interior_subset (h' (right_mem_segment ℝ u v)),
        fun _ ↦ interior_subset (h' (left_mem_segment ℝ u v))⟩
    · exact ⟨fun hu ↦ (interior_subset (h' (left_mem_segment ℝ u v)) hu).elim,
        fun hv ↦ (interior_subset (h' (right_mem_segment ℝ u v)) hv).elim⟩
  obtain ⟨z, hz, hf⟩ := hi
  exact ⟨z, hf, Metric.mem_closedBall'.mp (segment_subset_closedBall_left u v hz)⟩

/-- Lemma 2.47 (nri:s2:chart), eq:chart:boundary, including the empty frontier. -/
theorem cap_frontier (ho : IsOpen U) {u : Point m} (hu : u ∈ U) (r : ℝ) :
    r ≤ cappedDistance U u ↔ r ≤ 1 ∧ ∀ v ∈ frontier U, r ≤ dist u v := by
  rw [le_cap]
  apply and_congr_right
  intro _
  constructor
  · intro h v hv
    rw [dist_eq_norm]
    exact h v fun h' ↦ hv.2 (ho.interior_eq.symm ▸ h')
  · intro h v hv
    obtain ⟨z, hz, he⟩ := crossing (u := u) (v := v) (U := U) (fun e ↦ hv (e.mp hu))
    rw [← dist_eq_norm]
    exact (h z hz).trans he

/-- Lemma 2.47 (nri:s2:chart), wall property supplied by the proved dimension bound. -/
theorem frontier_wall (hu : 𝓢.DefSet U) (hn : (frontier U).Nonempty) :
    IsWall 𝓢 (frontier U) :=
  ⟨hn, isClosed_frontier, OMinimal.frontier_def hu, (Boundary.dimension_original 𝓢 m U hu).1⟩

end TransferBase
open TransferBase

/-- Lemma 2.47 (nri:s2:chart), eq:chart:distance-function and eq:chart:boundary.
Relative smallness follows from ordinary convergence for the cap and clearance
for the nonempty frontier. -/
theorem transfer_distance {𝓢 : OMinimal} {m : ℕ} {J : Set ℝ} {𝓓 : Set (Set ℝ)}
    {U : Set (Point m)} {δ : Point m → ℝ} {k : ℕ+} {b : ℝ → Point m} {w : ℝ → Point k}
    (ht : IsTimeFilter J 𝓓) (ho : IsOpen U) (hu : 𝓢.DefSet U)
    (hd : ∀ u, δ u = cappedDistance U u) (hb : J ∩ b ⁻¹' U ∈ 𝓓)
    (hw : Clearance 𝓢 𝓓 J b (fun t ↦ ‖w t‖)) (hw0 : HasLimit 𝓓 J w 0) :
    𝓢.DefScalar univ δ ∧ (∀ u v, |δ u - δ v| ≤ ‖u - v‖) ∧ U = {u | 0 < δ u} ∧
    ∀ ε : ℝ, 0 < ε → {t ∈ J | ‖w t‖ < ε * δ (b t)} ∈ 𝓓 := by
  rw [funext hd]
  refine ⟨cap_def hu, cap_lipschitz U, cap_domain ho, ?_⟩
  intro ε hε
  have h₀ := ht.inter hb (hw0 ε hε)
  rcases (frontier U).eq_empty_or_nonempty with he | hn
  · refine ht.upward h₀ ?_ (fun _ h ↦ h.1)
    rintro t ⟨⟨htJ, htU⟩, _, hlt⟩
    rw [sub_zero] at hlt
    have hl : 1 ≤ cappedDistance U (b t) :=
      (cap_frontier ho htU 1).mpr ⟨le_rfl, by simp [he]⟩
    exact ⟨htJ, hlt.trans_le (le_mul_of_one_le_right hε.le hl)⟩
  · have hw' := hw _ (frontier_wall hu hn) ε hε
    refine ht.upward (ht.inter h₀ hw') ?_ (fun _ h ↦ h.1)
    rintro t ⟨⟨⟨htJ, htU⟩, _, hlt⟩, _, hlt'⟩
    rw [sub_zero] at hlt
    have hl : min 1 (Metric.infDist (b t) (frontier U)) ≤ cappedDistance U (b t) :=
      (cap_frontier ho htU _).mpr ⟨min_le_left _ _, fun _ hv ↦
        (min_le_right _ _).trans (Metric.infDist_le_dist_of_mem hv)⟩
    refine ⟨htJ, lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hl hε.le)⟩
    rw [mul_min_of_nonneg _ _ hε.le, mul_one]
    exact lt_min hlt hlt'

/-- Lemma 2.47(vii) (nri:s2:chart), eq:chart:tests. A test change would
produce a frontier point closer than permitted by eq:chart:distance. -/
theorem transfer_tests {𝓢 : OMinimal} {m k : ℕ} {J D : Set ℝ} {𝓓 : Set (Set ℝ)}
    {b B : ℝ → Point m} {w n : ℝ → Point k} {H : ℝ}
    (h𝓓 : IsTimeFilter J 𝓓) (hD : D ∈ 𝓓) (hH : 1 ≤ H)
    (hc : ∀ t ∈ D, ‖concatenate (B t - b t) (n t)‖ ≤ 2 * H * ‖w t‖)
    (hw : Clearance 𝓢 𝓓 J b (fun t ↦ ‖w t‖)) :
    ∀ E : Set (Point m), 𝓢.DefSet E → {t ∈ J | b t ∈ E ↔ B t ∈ E} ∈ 𝓓 := by
  intro E hE
  rcases (frontier E).eq_empty_or_nonempty with he | hn
  · refine h𝓓.upward h𝓓.self_mem ?_ (fun _ h ↦ h.1)
    intro t ht
    refine ⟨ht, ?_⟩
    by_contra h
    obtain ⟨z, hz, _⟩ := crossing h
    rw [he] at hz
    exact hz
  · have ha := chart_distance h𝓓 hD hH hc hw _ (frontier_wall hE hn)
    refine h𝓓.upward ha ?_ (fun _ h ↦ h.1)
    rintro t ⟨ht, hl, _⟩
    refine ⟨ht, ?_⟩
    by_contra h
    obtain ⟨z, hz, hd⟩ := crossing h
    have hd' := (Metric.infDist_le_dist_of_mem hz).trans hd
    rw [dist_comm, dist_eq_norm] at hd'
    linarith [norm_nonneg (B t - b t)]

#print axioms TransferBase.le_cap
#print axioms TransferBase.cap_lipschitz
#print axioms TransferBase.cap_domain
#print axioms TransferBase.cap_test
#print axioms TransferBase.cap_def
#print axioms TransferBase.crossing
#print axioms TransferBase.cap_frontier
#print axioms TransferBase.frontier_wall
#print axioms transfer_distance
#print axioms transfer_tests

end DefinableGradient.NormalChart
