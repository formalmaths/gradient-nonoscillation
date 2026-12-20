module

public import DefinableGradient.CoverLocal
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring

/-! # Uniform bounds along a segment inside a set -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Cover

/-- Lemma 2.37 (pre:cover), alternative argument on a line segment.
Propagate a uniform local bound by continuous induction on the parameter. -/
theorem interval_bound {F : ℝ → ℝ} {C : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] t,
      |F s - F t| ≤ C * |s - t|) :
    |F 1 - F 0| ≤ C := by
  let I := Icc (0 : ℝ) 1
  have hc : ContinuousOn F I := by
    intro t ht
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq]
    apply squeeze_zero' (Eventually.of_forall fun s ↦ abs_nonneg _) (h t ht)
    have h0 : Continuous (fun s : ℝ ↦ C * |s - t|) :=
      continuous_const.mul (continuous_id.sub continuous_const).abs
    simpa using h0.continuousWithinAt (s := I) (x := t) |>.tendsto
  let A := {t : ℝ | |F t - F 0| ≤ C * t}
  have hA : IsClosed (A ∩ I) := by
    have h₁ : ContinuousOn (fun t ↦ |F t - F 0|) I := (hc.sub continuousOn_const).abs
    have h₂ : ContinuousOn (fun t ↦ C * t) I := continuousOn_const.mul continuousOn_id
    rw [inter_comm]
    exact (h₁.prodMk h₂).preimage_isClosed_of_isClosed isClosed_Icc
      OrderClosedTopology.isClosed_le'
  have hall : I ⊆ A := by
    apply hA.Icc_subset_of_forall_mem_nhdsWithin (by simp [A])
    rintro t ⟨ht, hti⟩
    have hright : 𝓝[>] t ≤ 𝓝[I] t := nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem hti)
    filter_upwards [(h t (Ico_subset_Icc_self hti)).filter_mono hright, self_mem_nhdsWithin]
      with s hs hts
    change t < s at hts
    rw [abs_of_pos (sub_pos.mpr hts)] at hs
    calc
      _ ≤ |F s - F t| + |F t - F 0| := abs_sub_le _ _ _
      _ ≤ C * (s - t) + C * t := add_le_add hs ht
      _ = C * s := by ring
  simpa [A] using hall (show (1 : ℝ) ∈ I from ⟨zero_le_one, le_rfl⟩)

/-- Lemma 2.37 (pre:cover). Whenever two points can be joined by their
straight segment inside E, local control yields global control on the pair. -/
theorem segment_bound {m : ℕ} {E : Set (Point m)} {f : Point m → ℝ} {K : ℝ}
    (hf : LocalBound E f K) {x y : Point m} (hs : segment ℝ x y ⊆ E) :
    |f x - f y| ≤ K * ‖x - y‖ := by
  let p := fun t : ℝ ↦ t • (x - y) + y
  have hp : Continuous p := (continuous_id.smul continuous_const).add continuous_const
  have hm : MapsTo p (Icc 0 1) E := by
    rw [segment_symm, segment_eq_image_lineMap] at hs
    exact fun t ht ↦ hs ⟨t, ht, rfl⟩
  have H : |f (p 1) - f (p 0)| ≤ K * ‖x - y‖ := by
    apply interval_bound (F := fun t ↦ f (p t))
    intro t ht
    have htend : Tendsto p (𝓝[Icc 0 1] t) (𝓝[E] (p t)) :=
      hp.continuousWithinAt.tendsto_nhdsWithin hm
    filter_upwards [htend.eventually (hf _ (hm ht))] with s h
    have hd : p s - p t = (s - t) • (x - y) := by
      simp only [p, add_sub_add_right_eq_sub, sub_smul]
    rw [hd, norm_smul, Real.norm_eq_abs] at h
    exact h.trans_eq (by ring)
  simpa [p] using H

/-- Lemma 2.37 (pre:cover). Convex pieces satisfy the uniform estimate
with exactly the same constant, including empty and singleton pieces. -/
theorem whitney_convex {m : ℕ} {E : Set (Point m)} (hc : Convex ℝ E) : Whitney E :=
  fun K hK ↦ ⟨K, hK, fun _ hf _ hx _ hy ↦ segment_bound hf (hc.segment_subset hx hy)⟩

#print axioms interval_bound
#print axioms segment_bound
#print axioms whitney_convex
end DefinableGradient.Cover
