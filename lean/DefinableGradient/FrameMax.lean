module

public import DefinableGradient.FrameTest
public import DefinableGradient.FourthCoordinate

/-! # Lemma 3.6, maximizing the operator norm over compact inner regions -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart
open Formula Minimum OMinimal
namespace Normal
variable (C : Normal)

/-- Lemma 3.6 (lem:width-restriction), the graph lies in the unit ball,
so the base is bounded. -/
theorem base_bounded : Bornology.IsBounded C.U := by
  refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
  intro u hu
  have hp := C.position.1 hu
  rw [Metric.mem_ball, dist_zero_right, C.position.2 _ hu] at hp
  refine le_trans ?_ (hp.le.trans C.flow.hε.2)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact (le_add_of_nonneg_right (sq_nonneg ‖C.h u‖)).trans_eq
    (Fourth.norm_cat u (C.h u)).symm

/-- Lemma 3.6 (lem:width-restriction), K_s using the distance to the complement. -/
def innerRegion (s : ℝ) := {x ∈ C.U | s ≤ Metric.infDist x C.Uᶜ}

theorem compact_region {s : ℝ} (hs : 0 < s) : IsCompact (C.innerRegion s) := by
  have he : C.innerRegion s = {x | s ≤ Metric.infDist x C.Uᶜ} := by
    ext x
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    by_contra h'
    exact hs.not_ge ((show s ≤ Metric.infDist x C.Uᶜ from h).trans_eq
      (Metric.infDist_zero_of_mem (show x ∈ C.Uᶜ from h')))
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨?_, C.base_bounded.subset fun _ h ↦ h.1⟩
  rw [he]
  exact isClosed_le continuous_const (Metric.continuous_infDist_pt _)

theorem region_family (hm : 1 ≤ C.m) (h0 : 0 ∉ C.U) : Family C.S C.innerRegion := by
  intro k hk u x hu hx
  have ht : Test C.S (fun w ↦ ∀ y : Point C.m, y ∉ C.U →
      u w ≤ 0 ∨ u w ^ 2 ≤ ‖x w - y‖ ^ 2) := by
    apply all_points hk hm
    exact both ((second _ _).mem (Nat.add_pos_left hk _) hm C.base.2).neg
      (((hu.lift _).le (Formula.const 0) C.S).disj
        ((hu.lift _).sq.le ((hx.lift _).sub (second _ _)).sq C.S))
  apply iff_test ((hx.mem hk hm C.base.2).conj ht)
  intro w
  apply and_congr_right
  intro _
  rw [Metric.le_infDist (show C.Uᶜ.Nonempty from ⟨0, h0⟩)]
  constructor
  · intro h y hy
    rw [dist_eq_norm]
    rcases h _ hy with h' | h'
    · exact h'.trans (norm_nonneg _)
    · exact le_of_sq_le_sq h' (norm_nonneg _)
  · intro h y hy
    rcases le_total (u w) 0 with h' | h'
    · exact Or.inl h'
    · exact Or.inr ((sq_le_sq₀ h' (norm_nonneg _)).mpr (by rw [← dist_eq_norm]; exact h hy))

/-- Lemma 3.6 (lem:width-restriction), the graph condition for a maximizer,
using all of U for the unused part of (0,1). -/
def maxima (b s : ℝ) :=
  {x ∈ C.U | s ∈ Ioo 0 b → x ∈ C.innerRegion s ∧
    ∀ y ∈ C.innerRegion s, ‖C.N y‖ ≤ ‖C.N x‖}

theorem maxima_family (hm : 1 ≤ C.m) (h0 : 0 ∉ C.U) (b : ℝ) :
    Family C.S (C.maxima b) := by
  intro k hk u x hu hx
  have h : Test C.S (fun w ↦ ∀ y ∈ C.innerRegion (u w),
      y ∈ C.U ∧ x w ∈ C.U ∧ ‖C.N y‖ ≤ ‖C.N (x w)‖) := by
    apply all_points hk hm
    have hk' := Nat.add_pos_left hk C.m
    exact both (C.region_family hm h0 hk' (hu.lift _) (second _ _))
      (frame_compare hm (dim C.m C.k).pos C.k.pos C.base.2 C.frame.2 hk' (second _ _) (hx.lift _))
  apply iff_test ((hx.mem hk hm C.base.2).conj
    (both (hu.inSet C.S (convex_Ioo 0 b)) ((C.region_family hm h0 hk hu hx).conj h)))
  intro w
  exact ⟨fun h' ↦ ⟨h'.1, fun hs ↦ ⟨(h'.2 hs).1, fun y hy ↦ ((h'.2 hs).2 y hy).2.2⟩⟩,
    fun h' ↦ ⟨h'.1, fun hs ↦ ⟨(h'.2 hs).1, fun y hy ↦ ⟨hy.1, h'.1, (h'.2 hs).2 y hy⟩⟩⟩⟩

/-- Lemma 3.6(i) (lem:width-restriction), eq:width-max. The operator norm
itself is maximized, including rectangular frames. -/
theorem frame_max (hm : 1 ≤ C.m) (h0 : 0 ∉ C.U) {δ : Point C.m → ℝ} {η : ℝ}
    (hc : Collar C δ η) :
    ∃ z : ℝ → Point C.m, MapsTo z (Ioo 0 1) C.U ∧
      C.S.DefMap (singletonCoord '' Ioo (0:ℝ) 1) (fun v ↦ z (v 0)) ∧
      ∃ b ∈ Ioo (0:ℝ) 1, ∀ s ∈ Ioo 0 b, s ≤ δ (z s) ∧
      ∀ y ∈ C.U, s ≤ δ y → ‖C.N y‖ ≤ ‖C.N (z s)‖ := by
  have hne : C.𝓙.Nonempty := ne_empty_iff_nonempty.mp fun he ↦
    C.time.proper (he ▸ C.visits.1)
  obtain ⟨t, ht⟩ := hne
  have hy : C.B t ∈ C.U := (C.tube.1 (C.coords t ht).1).1
  obtain ⟨b, hb, hb'⟩ := exists_between (lt_min (hc.1 _ hy).1 one_pos)
  obtain ⟨hbδ, hb1⟩ := lt_min_iff.mp hb'
  have hn (s : ℝ) (_hs : s ∈ Ioo (0 : ℝ) 1) : (C.maxima b s).Nonempty := by
    by_cases h : s ∈ Ioo 0 b
    · have he : (C.innerRegion s).Nonempty :=
        ⟨C.B t, hy, (h.2.trans hbδ).le.trans_eq (hc.1 _ hy).2⟩
      have hsub : C.innerRegion s ⊆ C.U := fun _ hi ↦ hi.1
      obtain ⟨x, hx, hg⟩ := (C.compact_region h.1).exists_isMaxOn he
        (C.frame.1.continuousOn.norm.mono hsub)
      exact ⟨x, hx.1, fun _ ↦ ⟨hx, fun _ hw ↦ hg hw⟩⟩
    · exact ⟨_, hy, fun hs' ↦ (h hs').elim⟩
  have hf : Family C.S (C.maxima b) := C.maxima_family hm h0 b
  obtain ⟨z, hz, hdef⟩ := hf.select hm (convex_Ioo 0 1)
    hn (fun _ _ ↦ C.base_bounded.subset fun _ hx ↦ hx.1)
  refine ⟨z, fun _ hu ↦ (hz _ hu).1, hdef, b, ⟨hb, hb1⟩, ?_⟩
  intro s hs
  obtain ⟨hx, hmax⟩ := (hz s ⟨hs.1, hs.2.trans hb1⟩).2 hs
  exact ⟨hx.2.trans_eq (hc.1 _ hx.1).2.symm, fun y hy' hd ↦
    hmax y ⟨hy', hd.trans_eq (hc.1 y hy').2⟩⟩

#print axioms base_bounded
#print axioms compact_region
#print axioms frame_max
end Normal
end DefinableGradient.NormalChart
