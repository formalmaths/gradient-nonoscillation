module

public import DefinableGradient.RowsPair
public import DefinableGradient.AngularLimit
public import DefinableGradient.FiberDifferentiation

/-! # Definable limits of the paired rows over the strip -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Rows
open OMinimal Formula Minimum

variable {S : OMinimal} {m : ℕ} {k : ℕ+} {U : Set (Point m)} {Q : Set (Point (m + 1))}
  {v : Point (m + 1) → Point k}

/-- Lemma 3.10 (lem:rows), test a selector value in an open ball
using the graph on Q and a squared-norm inequality. -/
theorem selector_ball_test {n : ℕ} (hn : 0 < n) (hv : S.DefMap Q v)
    {x : Point n → Point (m + 1)} {y : Point n → Point k} {e : Point n → ℝ}
    (hx : Tuple x) (hy : Tuple y) (he : Term e) :
    Test S (fun z ↦ x z ∈ Q ∧ dist (v (x z)) (y z) < e z) := by
  have ht := exists_point hn k.pos (P := fun t w ↦ (x t ∈ Q ∧ w = v (x t)) ∧
    0 < e t ∧ ‖w - y t‖ ^ 2 < e t ^ 2)
    ((graph hv (Nat.add_pos_right _ k.pos) (Nat.succ_pos m) (hx.lift k.val)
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

/-- Lemma 3.10 (lem:rows), definability of the epsilon-delta test
for a limit on a vertical initial interval. The formula requires that
all of this interval actually belongs to Q. -/
theorem limit_test (hv : S.DefMap Q v) :
    Test S (fun z : Point (m + k.val) ↦ ∀ e > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ s ∈ Ioo 0 δ, concatenate (fstCoord m _ z) (singletonCoord s) ∈ Q ∧
        dist (v (concatenate (fstCoord m _ z) (singletonCoord s))) (last m _ z) < e) := by
  let n := m + k.val
  have hn : 0 < n := Nat.add_pos_right m k.pos
  apply all_reals hn
  refine both ((Formula.const 0).lt (second n 1 0) S) ?_
  apply exists_real (Nat.succ_pos n)
  refine (((Formula.const 0).lt (second (n + 1) 1 0) S).conj ?_)
  apply all_reals (Nat.succ_pos _)
  let sr := second (n + 1 + 1) 1 0
  let d := (second (n + 1) 1 0).lift 1
  let e := ((second n 1 0).lift 1).lift 1
  let b := (((first m k.val).lift 1).lift 1).lift 1
  let y := (((second m k.val).lift 1).lift 1).lift 1
  refine both (((Formula.const 0).lt sr S).conj (sr.lt d S)) ?_
  exact selector_ball_test (Nat.succ_pos _) hv (b.cat sr.single) y e


/-- Lemma 3.10 (lem:rows), the vertical strip contains every point
directly above y for t in (0,1). -/
theorem strip_mem {y : Point m} (hy : y ∈ U) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    concatenate y (singletonCoord t) ∈ strip U := by
  unfold strip
  rw [mem_ofPred_eq,fstCoord_concat,last_concat]
  exact ⟨hy,ht⟩

/-- Lemma 3.10 (lem:rows), fiberwise monotonicity and a definable graph
give the limit ω at every base, without regularity of the selector. -/
theorem strip_limit (hm : 0 < m) (hu : S.DefSet U) (hv : S.DefMap (strip U) v)
    (hb : Bornology.IsBounded (v '' strip U)) :
    ∃ ω : Point m → Point k, S.DefMap U ω ∧ ∀ x ∈ U,
      Tendsto (fun t ↦ v (concatenate x (singletonCoord t))) (𝓝[>] 0) (𝓝 (ω x)) := by
  classical
  have hlim (x) (hx : x ∈ U) : ∃ j, Tendsto (fun t ↦ v (concatenate x (singletonCoord t)))
      (𝓝[>] 0) (𝓝 j) := by
    let g (t : ℝ) := v (concatenate x (singletonCoord t))
    have hg : S.DefMap (singletonCoord '' Ioo 0 1) (fun w ↦ g (w 0)) := by
      apply map_of_test
      have hset := Arc.real_range S (convex_Ioo (0 : ℝ) 1)
      have hdom := (first 1 k.val).mem (Nat.add_pos_right 1 k.pos) one_pos hset
      have hbase : Tuple (fun _ : Point (1 + k.val) ↦ x) := fun i ↦ Formula.const (x i)
      have hgraph := graph hv (Nat.add_pos_right 1 k.pos) (Nat.succ_pos m)
        (hbase.cat (first 1 k.val 0).single) (second 1 k.val)
      apply iff_test (hdom.conj hgraph)
      intro w
      apply and_congr_right
      intro hh
      obtain ⟨t,ht,he⟩ := hh
      have ht' := congrArg (fun q : Point 1 ↦ q 0) he
      change t = fstCoord 1 k.val w 0 at ht'
      exact and_iff_right (strip_mem hx (ht' ▸ ht))
    have hbd : Bornology.IsBounded (g '' Ioo 0 1) := by
      apply hb.subset
      rintro _ ⟨t,ht,rfl⟩
      exact ⟨_,strip_mem hx ht,rfl⟩
    exact Unary.bounded_limit_original S one_pos g hbd hg
  choose j hj using hlim
  let ω := fun x ↦ if hx : x ∈ U then j x hx else 0
  have hh (x) (hx : x ∈ U) :
      Tendsto (fun t ↦ v (concatenate x (singletonCoord t))) (𝓝[>] 0) (𝓝 (ω x)) := by
    simpa only [ω,dite_eq_left hx] using hj x hx
  refine ⟨ω,?_,hh⟩
  apply map_of_test
  have hdom := (first m k.val).mem (Nat.add_pos_right m k.pos) hm hu
  apply iff_test (hdom.conj (limit_test hv))
  intro z
  apply and_congr_right
  intro hx
  have hl := hh _ hx
  constructor
  · intro htest
    apply tendsto_nhds_unique _ hl
    apply Metric.tendsto_nhds.mpr
    intro e he
    obtain ⟨δ,hδ,ht⟩ := htest e he
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht' using (ht t ht').2
  · intro hy e he
    rw [hy]
    have hev := (Metric.tendsto_nhds.mp hl e he).and (Ioo_mem_nhdsGT one_pos)
    obtain ⟨δ,hδ,hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
    exact ⟨δ,hδ,fun s hs ↦ ⟨strip_mem hx (hδ' hs).2,(hδ' hs).1⟩⟩

#print axioms selector_ball_test
#print axioms limit_test
#print axioms strip_mem
#print axioms strip_limit

end DefinableGradient.NormalChart.Rows
