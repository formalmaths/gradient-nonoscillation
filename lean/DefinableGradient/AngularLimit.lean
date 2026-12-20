module

public import DefinableGradient.UnaryMonotoneOriginal
public import DefinableGradient.FiberGerm

/-! # The definable unit limit of the angular selector -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Barrier
open Formula OMinimal Minimum

variable {S : OMinimal} {k : ℕ+} {U : Set (Point 1)} {Q : Set (Point (1 + 1))}
  {v : Point (1 + 1) → Point k}

/-- Lemma 2.56 (nri:s2:angular), test a selector value in an open ball
using the graph on Q and a squared-norm inequality. -/
theorem selector_ball_test {n : ℕ} (hn : 0 < n) (hv : S.DefMap Q v)
    {x : Point n → Point (1 + 1)} {y : Point n → Point k} {e : Point n → ℝ}
    (hx : Tuple x) (hy : Tuple y) (he : Term e) :
    Test S (fun z ↦ x z ∈ Q ∧ dist (v (x z)) (y z) < e z) := by
  have ht := exists_point hn k.pos (P := fun t w ↦ (x t ∈ Q ∧ w = v (x t)) ∧
    0 < e t ∧ ‖w - y t‖ ^ 2 < e t ^ 2)
    ((graph hv (Nat.add_pos_right _ k.pos) (by decide : 0 < 2) (hx.lift k.val)
      (second _ k.val)).conj
      (((Formula.const 0).lt (he.lift k.val) S).conj
        (((second n k.val).sub (hy.lift k.val)).sq.lt (he.lift k.val).sq S)))
  apply iff_test ht
  intro z
  constructor
  · rintro ⟨_,⟨hz,rfl⟩,hp,hd⟩
    exact ⟨hz,by rw [dist_eq_norm]; exact (sq_lt_sq₀ (norm_nonneg _) hp.le).mp hd⟩
  · rintro ⟨hz,hd⟩
    have hp := (dist_nonneg.trans_lt hd)
    refine ⟨_,⟨hz,rfl⟩,hp,?_⟩
    rw [dist_eq_norm] at hd
    exact (sq_lt_sq₀ (norm_nonneg _) hp.le).mpr hd

/-- Lemma 2.56 (nri:s2:angular), definability of the epsilon-delta test
for a limit on a vertical initial interval. The formula requires that
all of this interval actually belongs to Q. -/
theorem angular_limit_test (hv : S.DefMap Q v) :
    Test S (fun z : Point (1 + k.val) ↦ ∀ e > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ s ∈ Ioo 0 δ, concatenate (fstCoord 1 _ z) (singletonCoord s) ∈ Q ∧
        dist (v (concatenate (fstCoord 1 _ z) (singletonCoord s))) (last 1 _ z) < e) := by
  let n := 1 + k.val
  have hn : 0 < n := Nat.add_pos_right 1 k.pos
  apply all_reals hn
  refine both ((Formula.const 0).lt (second n 1 0) S) ?_
  apply exists_real (Nat.succ_pos n)
  refine (((Formula.const 0).lt (second (n + 1) 1 0) S).conj ?_)
  apply all_reals (Nat.succ_pos _)
  let sr := second (n + 1 + 1) 1 0
  let d := (second (n + 1) 1 0).lift 1
  let e := ((second n 1 0).lift 1).lift 1
  let b := (((first 1 k.val).lift 1).lift 1).lift 1
  let y := (((second 1 k.val).lift 1).lift 1).lift 1
  refine both (((Formula.const 0).lt sr S).conj (sr.lt d S)) ?_
  exact selector_ball_test (Nat.succ_pos _) hv (b.cat sr.single) y e

/-- Lemma 2.56 (nri:s2:angular). A nonempty vertical
germ contains an initial interval by decomposition on the line. Every
bounded unit-valued fiber has a limit by monotonicity. The limit has norm
one and its graph is the definable epsilon-delta relation. -/
theorem angular_limits (hU : S.DefSet U) (hQ : S.DefSet Q) (hv : S.DefMap Q v)
    (hunit : ∀ z ∈ Q, ‖v z‖ = 1)
    (hcl : ∀ x ∈ U, (0 : ℝ) ∈ closure {s ∈ Ioi (0 : ℝ) | concatenate x (singletonCoord s) ∈ Q})
    {R : ℝ} (hR : 0 < R) :
    ∃ h : Point 1 → Point k, S.DefMap U h ∧ ∀ x ∈ U, ‖h x‖ = 1 ∧ ∃ η ∈ Ioo 0 R,
      (∀ s ∈ Ioo 0 η, concatenate x (singletonCoord s) ∈ Q) ∧
      Tendsto (fun s ↦ v (concatenate x (singletonCoord s))) (𝓝[>] 0) (𝓝 (h x)) := by
  classical
  have local_limit (x) (hx : x ∈ U) : ∃ j : Point k, ‖j‖ = 1 ∧ ∃ η ∈ Ioo 0 R,
      (∀ s ∈ Ioo 0 η, concatenate x (singletonCoord s) ∈ Q) ∧
      Tendsto (fun s ↦ v (concatenate x (singletonCoord s))) (𝓝[>] 0) (𝓝 j) := by
    obtain ⟨_,a,ha,hcell⟩ := Unary.vertical_interval hQ x rfl (hcl x hx)
    let η := min a (R/2)
    have hη : η ∈ Ioo 0 R := ⟨lt_min ha (half_pos hR),(min_le_right _ _).trans_lt
      (half_lt_self hR)⟩
    have hstrip (s) (hs : s ∈ Ioo 0 η) :=
      (hcell (show s ∈ Ioo 0 a from ⟨hs.1,hs.2.trans_le (min_le_left _ _)⟩)).2
    let f (s : ℝ) := v (concatenate x (singletonCoord s))
    have hf : S.DefMap (singletonCoord '' Ioo 0 η) (fun w ↦ f (w 0)) := by
      apply map_of_test
      have hset := Arc.real_range S (convex_Ioo (0 : ℝ) η)
      have hdom := (first 1 k.val).mem (Nat.add_pos_right 1 k.pos) one_pos hset
      have hbase : Tuple (fun _ : Point (1 + k.val) ↦ x) := fun i ↦ Formula.const (x i)
      have hgraph := graph hv (Nat.add_pos_right 1 k.pos) (by decide : 0 < 2)
        (hbase.cat (first 1 k.val 0).single) (second 1 k.val)
      apply iff_test (hdom.conj hgraph)
      intro w
      apply and_congr_right
      rintro ⟨t,ht,he⟩
      have ht' := congrArg (fun q : Point 1 ↦ q 0) he
      change t = fstCoord 1 k.val w 0 at ht'
      exact and_iff_right (hstrip _ (ht' ▸ ht))
    have hb : Bornology.IsBounded (f '' Ioo 0 η) := isBounded_iff_forall_norm_le.mpr
      ⟨1,by rintro _ ⟨s,hs,rfl⟩; exact (hunit _ (hstrip s hs)).le⟩
    obtain ⟨j,hj⟩ := Unary.bounded_limit_original S hη.1 f hb hf
    have hone : (fun s ↦ ‖f s‖) =ᶠ[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [Ioo_mem_nhdsGT hη.1] with s hs using hunit _ (hstrip s hs)
    exact ⟨j,tendsto_nhds_unique hj.norm (tendsto_const_nhds.congr' hone.symm),η,hη,hstrip,hj⟩
  choose j hj using local_limit
  let h := fun x ↦ if hx : x ∈ U then j x hx else 0
  have hh (x) (hx : x ∈ U) : ‖h x‖ = 1 ∧ ∃ η ∈ Ioo 0 R,
      (∀ s ∈ Ioo 0 η, concatenate x (singletonCoord s) ∈ Q) ∧
      Tendsto (fun s ↦ v (concatenate x (singletonCoord s))) (𝓝[>] 0) (𝓝 (h x)) := by
    simpa only [h,dite_eq_left hx] using hj x hx
  refine ⟨h,?_,hh⟩
  apply map_of_test
  have hdom := (first 1 k.val).mem (Nat.add_pos_right 1 k.pos) one_pos hU
  apply iff_test (hdom.conj (angular_limit_test hv))
  intro z
  apply and_congr_right
  intro hx
  obtain ⟨_,η,hη,hstrip,hlim⟩ := hh _ hx
  constructor
  · intro htest
    apply tendsto_nhds_unique _ hlim
    apply Metric.tendsto_nhds.mpr
    intro e he
    obtain ⟨δ,hδ,ht⟩ := htest e he
    filter_upwards [Ioo_mem_nhdsGT hδ] with s hs using (ht s hs).2
  · intro hy e he
    rw [hy]
    have hev := (Metric.tendsto_nhds.mp hlim e he).and (Ioo_mem_nhdsGT hη.1)
    obtain ⟨δ,hδ,hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
    exact ⟨δ,hδ,fun s hs ↦ ⟨hstrip s (hδ' hs).2,(hδ' hs).1⟩⟩

#print axioms selector_ball_test
#print axioms angular_limit_test
#print axioms angular_limits

end DefinableGradient.Barrier
