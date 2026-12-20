module

public import DefinableGradient.GradientDef
public import DefinableGradient.Frontier
public import DefinableGradient.UnarySmooth
import DefinableGradient.DimensionOriginal
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Dense open definable restrictions for Lemma 3.6(ii) -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Generic
open Formula Minimum OMinimal
variable {m k : ℕ} {S : OMinimal} {U V W : Set (Point m)} {f : Point m → ℝ}

/-- Lemma 3.6(ii) (lem:width-restriction). An open definable subset
on which to restrict, dense in the initial open domain. -/
structure Good (S : OMinimal) (U V : Set (Point m)) : Prop where
  sub : V ⊆ U
  op : IsOpen V
  defSet : S.DefSet V
  dense : U ⊆ closure V

/-- Lemma 3.6(ii) (lem:width-restriction), successive dense restrictions. -/
theorem Good.trans (h : Good S U V) (g : Good S V W) : Good S U W :=
  ⟨g.sub.trans h.sub, g.op, g.defSet, h.dense.trans (closure_minimal g.dense isClosed_closure)⟩

/-- Lemma 3.6(ii) (lem:width-restriction), a finite intersection step. -/
theorem Good.inter (h : Good S U V) (g : Good S U W) : Good S U (V ∩ W) := by
  have hv : Test S (fun x ↦ x ∈ V) := h.defSet
  have hw : Test S (fun x ↦ x ∈ W) := g.defSet
  refine ⟨inter_subset_left.trans h.sub, h.op.inter g.op, hv.conj hw, ?_⟩
  intro x hx
  apply mem_closure_iff.mpr
  intro R hr hxr
  obtain ⟨y, hyr, hyv⟩ := mem_closure_iff.mp (h.dense hx) R hr hxr
  obtain ⟨z, ⟨hzr, hzv⟩, hzw⟩ := mem_closure_iff.mp (g.dense (h.sub hyv))
    (R ∩ V) (hr.inter h.op) ⟨hyr, hyv⟩
  exact ⟨z, hzr, hzv, hzw⟩

/-- Lemma 3.6(ii) (lem:width-restriction), simultaneous restriction
for finitely many derivative components. -/
theorem good_finite {ι : Type*} [Finite ι] (ho : IsOpen U) (hu : S.DefSet U)
    {P : ι → Set (Point m) → Prop} (h : ∀ i, ∃ V, Good S U V ∧ P i V)
    (hmono : ∀ i V W, W ⊆ V → P i V → P i W) :
    ∃ V, Good S U V ∧ ∀ i, P i V := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ V, Good S U V ∧ ∀ i ∈ s, P i V by
    obtain ⟨V, hv, hp⟩ := this Finset.univ
    exact ⟨V, hv, fun i ↦ hp i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨U, ⟨Subset.rfl, ho, hu, subset_closure⟩, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨V, hv, hp⟩ := ih
    obtain ⟨W, hw, hq⟩ := h i
    refine ⟨V ∩ W, hv.inter hw, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact hmono _ W _ inter_subset_right hq
    · exact hmono _ V _ inter_subset_left (hp _ hj')

/-- Lemma 3.6(ii) (lem:width-restriction), taking the interior of a
definable dense set preserves density in an open domain. -/
theorem good_interior (ho : IsOpen U) (hs : V ⊆ U) (hv : S.DefSet V)
    (h : ∀ W ⊆ U, IsOpen W → W.Nonempty → (W ∩ V).Nonempty) :
    Good S U (interior V) := by
  refine ⟨interior_subset.trans hs, isOpen_interior, S.interior_def hv, ?_⟩
  apply Boundary.dense_interior ho _ (Boundary.frontier_thin hv)
  intro x hx
  apply mem_closure_iff.mpr
  intro R hr hxr
  obtain ⟨y, ⟨hyr, _⟩, hyv⟩ := h (R ∩ U) inter_subset_right (hr.inter ho) ⟨x,hxr,hx⟩
  exact ⟨y, hyr, hyv⟩

/-- Lemma 3.6(ii) (lem:width-restriction), continuity on an open domain
can be tested entirely on the restricted graph. -/
theorem continuous_test (hm : 0 < m) (ho : IsOpen U) (hf : S.DefScalar U f) :
    S.DefSet {x ∈ U | ContinuousAt f x} := by
  have ht : Test S (fun x ↦ ∃ u : ℝ, (x ∈ U ∧ u = f x) ∧ ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ y : Point m, ∀ v : ℝ, (y ∈ U ∧ v = f y) →
        ‖y - x‖^2 < δ^2 → (v - u)^2 < ε^2) := by
    apply exists_real hm
    apply Test.conj (scalar hf (Nat.succ_pos _) hm (first m 1) (second m 1 0))
    apply all_reals (Nat.succ_pos _)
    apply both ((Formula.const 0).lt (second (m + 1) 1 0) S)
    apply exists_real (Nat.succ_pos _)
    apply Test.conj ((Formula.const 0).lt (second (m + 1 + 1) 1 0) S)
    apply all_points (Nat.succ_pos _) hm
    apply all_reals (Nat.add_pos_right _ hm)
    have hy := (second (m + 1 + 1 + 1) m).lift 1
    have hv := second (m + 1 + 1 + 1 + m) 1 0
    have hx := ((((first m 1).lift 1).lift 1).lift m).lift 1
    have hu := ((((second m 1 0).lift 1).lift 1).lift m).lift 1
    have he := (((second (m + 1) 1 0).lift 1).lift m).lift 1
    have hd := ((second (m + 1 + 1) 1 0).lift m).lift 1
    exact both (scalar hf (Nat.succ_pos _) hm hy hv)
      (both ((hy.sub hx).sq.lt hd.sq S) ((hv.sub hu).sq.lt he.sq S))
  apply iff_test (Q := fun x ↦ x ∈ U ∧ ContinuousAt f x) ht
  intro x
  constructor
  · rintro ⟨_, ⟨hx, rfl⟩, hg⟩
    refine ⟨hx, (continuousWithinAt_iff_continuousAt (ho.mem_nhds hx)).mp ?_⟩
    apply Metric.continuousWithinAt_iff.mpr
    intro ε he
    obtain ⟨δ, hd, h⟩ := hg ε he
    refine ⟨δ, hd, fun y hy hxy ↦ ?_⟩
    rw [dist_eq_norm] at hxy
    rw [Real.dist_eq]
    exact (sq_lt_sq.mp (h y _ ⟨hy,rfl⟩ ((sq_lt_sq₀ (norm_nonneg _) hd.le).mpr hxy))).trans_eq
      (abs_of_pos he)
  · rintro ⟨hx, hg⟩
    refine ⟨_, ⟨hx, rfl⟩, ?_⟩
    intro ε he
    obtain ⟨δ, hd, h⟩ := Metric.continuousAt_iff.mp hg ε he
    refine ⟨δ, hd, ?_⟩
    rintro y _ ⟨_, rfl⟩ hy
    rw [sq_lt_sq, abs_of_pos he, ← Real.dist_eq]
    exact h (by rw [dist_eq_norm]; exact (sq_lt_sq₀ (norm_nonneg _) hd.le).mp hy)

#print axioms Good
#print axioms Good.trans
#print axioms Good.inter
#print axioms good_finite
#print axioms good_interior
#print axioms continuous_test

/-- Lemma 3.6(ii) (lem:width-restriction), off rational sublevel
frontiers a real-valued function on an open domain is continuous. -/
theorem continuous_off (ho : IsOpen U) {x : Point m} (hx : x ∈ U)
    (h : ∀ q : ℚ, x ∉ frontier {t ∈ U | f t ≤ (q : ℝ)}) : ContinuousAt f x := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨q, haq, hqx⟩ := exists_rat_btwn ha
    let A := {t ∈ U | f t ≤ (q : ℝ)}
    have hA : x ∈ Aᶜ := fun hx' ↦ hqx.not_ge hx'.2
    have hn : Aᶜ ∈ 𝓝 x := by
      rw [← mem_interior_iff_mem_nhds, mem_interior_iff_notMem_frontier hA, frontier_compl]
      exact h q
    filter_upwards [hn, ho.mem_nhds hx] with t ht ht'
    exact haq.trans (lt_of_not_ge fun hle ↦ ht ⟨ht', hle⟩)
  · intro b hb
    obtain ⟨q, hxq, hqb⟩ := exists_rat_btwn hb
    let A := {t ∈ U | f t ≤ (q : ℝ)}
    have hA : x ∈ A := ⟨hx, hxq.le⟩
    have hn : A ∈ 𝓝 x :=
      mem_interior_iff_mem_nhds.mp ((mem_interior_iff_notMem_frontier hA).mpr (h q))
    filter_upwards [hn] with t ht
    exact ht.2.trans_lt hqb

/-- Lemma 3.6(ii) (lem:width-restriction), countably many closed
nowhere dense frontiers cannot cover any nonempty open set. -/
theorem generic_continuous (hm : 0 < m) (ho : IsOpen U) (hf : S.DefScalar U f) :
    ∃ V, Good S U V ∧ ContinuousOn f V := by
  let A := fun q : ℚ ↦ {t ∈ U | f t ≤ (q : ℝ)}
  have hdef (q : ℚ) : S.DefSet (A q) := by
    have ht : Test S (fun x ↦ ∃ u : ℝ, (x ∈ U ∧ u = f x) ∧ u ≤ (q : ℝ)) := by
      apply exists_real hm
      exact (scalar hf (Nat.succ_pos _) hm (first m 1) (second m 1 0)).conj
        ((second m 1 0).le (Formula.const _) S)
    apply iff_test (Q := fun x ↦ x ∈ A q) ht
    intro x
    exact ⟨fun ⟨_, ⟨hx, rfl⟩, he⟩ ↦ ⟨hx, he⟩, fun h ↦ ⟨_, ⟨h.1, rfl⟩, h.2⟩⟩
  have hempty : interior (⋃ q, frontier (A q)) = ∅ := interior_iUnion_of_isClosed
    (fun _ ↦ isClosed_frontier) (fun q ↦ by
      rw [IsNowhereDense, isClosed_frontier.closure_eq]
      exact Boundary.frontier_thin (hdef q))
  refine ⟨_, good_interior (V := {x ∈ U | ContinuousAt f x}) ho
      (fun _ h ↦ h.1) (continuous_test hm ho hf) ?_,
    fun _ hx ↦ (interior_subset hx).2.continuousWithinAt⟩
  intro W hw hwop hne
  by_contra h
  have hsub : W ⊆ ⋃ q, frontier (A q) := by
    intro x hx
    by_contra hn
    exact h ⟨x, hx, hw hx, continuous_off ho (hw hx)
      (fun q hq ↦ hn (mem_iUnion.mpr ⟨q, hq⟩))⟩
  exact (hne.mono (interior_maximal hsub hwop)).ne_empty hempty

#print axioms continuous_off
#print axioms generic_continuous

end DefinableGradient.Generic
