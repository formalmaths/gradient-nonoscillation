module

public import DefinableGradient.CapEndGraph

/-! # The definable endpoint map on the entire base -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Cap.Endpoint
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp
variable {j l : ℕ+} {S : OMinimal} {O : Set (Point j)}
    {b w : ℝ} {G : Point j × ℝ → Point l} {A : Point j → Point l} {y : Point j}
open Levels.Choice

/-- Lemma 5.3 (lem:cap-extension). The bounded monotonicity argument
over an arbitrary positive interval, using the limit graph test of 3.10. -/
theorem limit_map {m k : ℕ+} {U : Set (Point m)}
    {v : Point (m.val + 1) → Point k}
    (hpos : 0 < b) (hu : S.DefSet U) (hv : S.DefMap (tube U b) v)
    (hb : Bornology.IsBounded (v '' tube U b)) :
    ∃ ω : Point m → Point k, S.DefMap U ω ∧ ∀ x ∈ U,
      Tendsto (fun t ↦ v (concatenate x (singletonCoord t))) (𝓝[>] 0) (𝓝 (ω x)) := by
  have hm := m.pos
  have strip_mem {x : Point m} (hx : x ∈ U) {s} (hs : s ∈ Ioo 0 b) :=
    (over (y := x) (s := s) (O := U) (b := b)).mpr ⟨hx,hs⟩
  classical
  have hlim (x) (hx : x ∈ U) : ∃ j, Tendsto (fun t ↦ v (concatenate x (singletonCoord t)))
      (𝓝[>] 0) (𝓝 j) := by
    let g (t : ℝ) := v (concatenate x (singletonCoord t))
    have hg : S.DefMap (singletonCoord '' Ioo 0 b) (fun w ↦ g (w 0)) := by
      apply map_of_test
      have hset := Arc.real_range S (convex_Ioo (0 : ℝ) b)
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
    have hbd : Bornology.IsBounded (g '' Ioo 0 b) := by
      apply hb.subset
      rintro _ ⟨t,ht,rfl⟩
      exact ⟨_,strip_mem hx ht,rfl⟩
    exact Unary.bounded_limit_original S hpos g hbd hg
  choose j hj using hlim
  let ω := fun x ↦ if hx : x ∈ U then j x hx else 0
  have hh (x) (hx : x ∈ U) :
      Tendsto (fun t ↦ v (concatenate x (singletonCoord t))) (𝓝[>] 0) (𝓝 (ω x)) := by
    simpa only [ω,dite_eq_left hx] using hj x hx
  refine ⟨ω,?_,hh⟩
  apply map_of_test
  have hdom := (first m k.val).mem (Nat.add_pos_right m k.pos) hm hu
  apply iff_test (hdom.conj (Rows.limit_test hv))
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
    have hev := (Metric.tendsto_nhds.mp hl e he).and (Ioo_mem_nhdsGT hpos)
    obtain ⟨δ,hδ,hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
    exact ⟨δ,hδ,fun s hs ↦ ⟨strip_mem hx (hδ' hs).2,(hδ' hs).1⟩⟩

/-- Lemma 5.3 (lem:cap-extension, before eq:cap-oscillation). Construct
A on all of O and return to the original endpoint. -/
theorem endpoint_map (hd : S.DefSet O) (hb : 0 < b) (hw : w = 0 ∨ w = b)
    (hbd : Bornology.IsBounded (G '' (O ×ˢ Ioo 0 b))) (hg : DefGraph S (O ×ˢ Ioo 0 b) G) :
    ∃ A : Point j → Point l, S.DefMap O A ∧
      (∀ y ∈ O, Tendsto (fun t ↦ G (y,reflect b w t)) (𝓝[>] 0) (𝓝 (A y))) ∧
      ∀ y ∈ O, Tendsto (fun s ↦ G (y,s)) (𝓝[Ioo 0 b] w) (𝓝 (A y)) := by
  have h : Bornology.IsBounded (reflected G b w '' tube O b) := by
    apply hbd.subset
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨((readPair x).1,reflect b w (readPair x).2),⟨hx.1,(reflection hb hw).1 hx.2⟩,rfl⟩
  obtain ⟨A,ha,hl⟩ := limit_map hb hd (reflected_def hd hb hw hg) h
  simp only [read_reflected] at hl
  refine ⟨A,ha,hl,fun x hx ↦ ?_⟩
  have ht := (hl x hx).comp (toward_zero hb hw)
  simpa only [Function.comp_def,(reflection hb hw).2.1 _] using ht

#print axioms limit_map
#print axioms endpoint_map

end DefinableGradient.Cap.Endpoint
