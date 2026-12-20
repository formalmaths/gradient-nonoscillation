module

public import DefinableGradient.ArcCoords
public import DefinableGradient.ArcDef
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Discontinuities of a scalar definable observation

Auxiliary result for the finite smooth subdivision of Lemma 2.36.
The graph of a function on the closed unit interval suffices to test its
continuity at interior points. A discontinuity occurs on the frontier
of a rational sublevel set.
-/

@[expose] public section
noncomputable section
open Set WithLp Filter Topology
namespace DefinableGradient.Arc
open Minimum OMinimal

/-- Lemma 2.36 (lem:graph-arc), continuity at a graph point. Quantify
over all points of the graph and square both distance comparisons. -/
def continuityTest (f : ℝ → ℝ) (x u : ℝ) : Prop :=
  ∀ ε ∈ Ioi (0 : ℝ), ∃ δ ∈ Ioi (0 : ℝ), ∀ y ∈ Icc (0 : ℝ) 1,
    (y - x)^2 < δ^2 → (f y - u)^2 < ε^2

/-- Lemma 2.36 (lem:graph-arc). The three quantifiers of the continuity
test correspond to projections over the graph and two positive half-lines. -/
theorem continuityTest_def (S : OMinimal) (f : ℝ → ℝ)
    (hf : S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ f (x 0))) :
    Test S (fun z : Point 2 ↦ continuityTest f (z 0) (z 1)) := by
  let X : Fin 6 → MvPolynomial (Fin 6) ℝ := MvPolynomial.X
  have h1 := poly_lt S (by decide : 0 < 6) ((X 4 - X 0)^2) (X 3 ^ 2)
  have h2 := poly_lt S (by decide : 0 < 6) ((X 5 - X 1)^2) (X 2 ^ 2)
  have hp : Test S (fun z : Point 6 ↦
      (z 4 - z 0)^2 < (z 3)^2 → (z 5 - z 1)^2 < (z 2)^2) := by
    simpa only [X, map_pow, map_sub, MvPolynomial.eval_X, not_and, not_not] using
      (h1.conj h2.neg).neg
  have hpos := real_range S (convex_Ioi 0)
  have hg := forall_image (by decide : 0 < 4) (by decide : 0 < 2) (tag_def S f hf) hp
  have hδ := exists_image (by decide : 0 < 3) one_pos hpos hg
  exact forall_image (by decide : 0 < 2) one_pos hpos hδ

/-- Lemma 2.36 (lem:graph-arc). At an interior point, the test is
equivalent to ordinary continuity of the ambient representative. -/
theorem continuityTest_iff (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    continuityTest f x (f x) ↔ ContinuousAt f x := by
  have hu : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  rw [← continuousWithinAt_iff_continuousAt hu, Metric.continuousWithinAt_iff]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    simpa only [sq_lt_sq, abs_of_pos (show 0 < δ from hδ), abs_of_pos hε,
      Real.dist_eq] using hd y hy
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    simpa only [sq_lt_sq, abs_of_pos hδ, abs_of_pos (show 0 < ε from hε),
      Real.dist_eq] using hd hy

/-- Lemma 2.36 (lem:graph-arc). Project the graph points failing the
continuity test and apply the one-dimensional defining condition. -/
theorem discont_def (S : OMinimal) (f : ℝ → ℝ)
    (hf : S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ f (x 0))) :
    FiniteConvexUnion {t ∈ Ioo (0 : ℝ) 1 | ¬ContinuousAt f t} := by
  have hg : Test S (fun z : Point 2 ↦ z ∈ tag f '' Icc (0 : ℝ) 1) := tag_def S f hf
  have hi : Test S (fun z : Point 2 ↦ z 0 ∈ Ioo (0 : ℝ) 1) := by
    apply (S.defSet_pos (by decide : 0 < 2) _).mpr
    simpa using S.polynomial (by decide : 0 < 2) (MvPolynomial.X 0) _ (convex_Ioo 0 1)
  have hb := hg.conj (hi.conj (continuityTest_def S f hf).neg)
  have hp := S.project (n := 1) (m := 1) hb
  have hl := S.line ((S.defSet_pos one_pos _).mp hp)
  convert hl using 1
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    refine ⟨tag f x, ⟨mem_image_of_mem _ (Ioo_subset_Icc_self hx), hx, ?_⟩, ?_⟩
    · exact mt (continuityTest_iff f hx).mp hn
    · exact fstCoord_concat _ _
  · rintro ⟨_, ⟨⟨y, _, rfl⟩, hy, hn⟩, he⟩
    have hxy : y = x := congrArg (fun z : Point 1 ↦ z 0) he
    subst y
    exact ⟨hy, mt (continuityTest_iff f hy).mpr hn⟩

#print axioms continuityTest
#print axioms continuityTest_def
#print axioms continuityTest_iff
#print axioms discont_def

/-- Lemma 2.36 (lem:graph-arc). A finite union of convex subsets of the
line has nowhere dense frontier. An open interval of frontier points would
force both the set and its complement to meet every open subinterval. -/
theorem frontier_nowhere {A : Set ℝ} (ha : FiniteConvexUnion A) :
    IsNowhereDense (frontier A) := by
  rw [IsNowhereDense, isClosed_frontier.closure_eq]
  by_contra he
  obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.mp he
  obtain ⟨l, r, hxr, hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (mem_interior_iff_mem_nhds.mp hx)
  apply Boundary.no_dense_fiber ha isOpen_Ioo (convex_Ioo l r) ⟨x, hxr⟩
  intro V hV hne hsub
  obtain ⟨t, ht⟩ := hne
  have hfront := hi (hsub ht)
  rw [frontier_eq_closure_inter_closure] at hfront
  obtain ⟨y, hy, hya⟩ := mem_closure_iff.mp hfront.1 V hV ht
  obtain ⟨z, hz, hza⟩ := mem_closure_iff.mp hfront.2 V hV ht
  exact ⟨y, hy, z, hz, hya, hza⟩

/-- Lemma 2.36 (lem:graph-arc). Away from the rational sublevel
frontiers, each strict bound on the value persists in a neighborhood. -/
theorem continuous_off_frontiers (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (h : ∀ q : ℚ, x ∉ frontier {t ∈ Icc (0 : ℝ) 1 | f t ≤ (q : ℝ)}) :
    ContinuousAt f x := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨q, haq, hqx⟩ := exists_rat_btwn ha
    let A := {t ∈ Icc (0 : ℝ) 1 | f t ≤ (q : ℝ)}
    have hA : x ∈ Aᶜ := fun hx' ↦ hqx.not_ge hx'.2
    have hn : Aᶜ ∈ 𝓝 x := by
      rw [← mem_interior_iff_mem_nhds, mem_interior_iff_notMem_frontier hA, frontier_compl]
      exact h q
    filter_upwards [hn, Icc_mem_nhds hx.1 hx.2] with t ht ht'
    exact haq.trans (lt_of_not_ge fun hle ↦ ht ⟨ht', hle⟩)
  · intro b hb
    obtain ⟨q, hxq, hqb⟩ := exists_rat_btwn hb
    let A := {t ∈ Icc (0 : ℝ) 1 | f t ≤ (q : ℝ)}
    have hA : x ∈ A := ⟨Ioo_subset_Icc_self hx, hxq.le⟩
    have hn : A ∈ 𝓝 x :=
      mem_interior_iff_mem_nhds.mp ((mem_interior_iff_notMem_frontier hA).mpr (h q))
    filter_upwards [hn] with t ht
    exact ht.2.trans_lt hqb

/-- Lemma 2.36 (lem:graph-arc), the finite continuity subdivision needed
in the scalar case, including for a definable derivative. -/
theorem finite_discont (S : OMinimal) (f : ℝ → ℝ)
    (hf : S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ f (x 0))) :
    {t ∈ Ioo (0 : ℝ) 1 | ¬ContinuousAt f t}.Finite := by
  let A := fun q : ℚ ↦ frontier {t ∈ Icc (0 : ℝ) 1 | f t ≤ (q : ℝ)}
  have hempty : interior (⋃ q, A q) = ∅ := interior_iUnion_of_isClosed
    (fun _ ↦ isClosed_frontier) (fun q ↦ frontier_nowhere (sublevel S f hf q))
  have hsub : {t ∈ Ioo (0 : ℝ) 1 | ¬ContinuousAt f t} ⊆ ⋃ q, A q := by
    rintro x ⟨hx, hbad⟩
    by_contra hn
    exact hbad (continuous_off_frontiers f hx fun q hq ↦ hn (mem_iUnion.mpr ⟨q, hq⟩))
  obtain ⟨P, hp, hc, he⟩ := discont_def S f hf
  rw [← he] at hsub ⊢
  apply hp.sUnion
  intro V hV
  have hsingle : V.Subsingleton := by
    have hlt (a b : ℝ) (ha : a ∈ V) (hb : b ∈ V) (hab : a < b) : False := by
      have hi : Ioo a b ⊆ ⋃ q, A q :=
        Ioo_subset_Icc_self.trans (((hc V hV).ordConnected.out ha hb).trans
          ((subset_sUnion_of_mem hV).trans hsub))
      have hn := (nonempty_Ioo.mpr hab).mono (interior_maximal hi isOpen_Ioo)
      exact hn.ne_empty hempty
    intro x hx y hy
    exact le_antisymm (le_of_not_gt (hlt y x hy hx)) (le_of_not_gt (hlt x y hx hy))
  exact hsingle.finite

#print axioms frontier_nowhere
#print axioms continuous_off_frontiers
#print axioms finite_discont

end DefinableGradient.Arc
