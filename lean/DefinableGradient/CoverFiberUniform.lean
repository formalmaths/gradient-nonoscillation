module

public import DefinableGradient.CoverFiber
public import DefinableGradient.Quantifiers
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Uniform finiteness of the planar fibers in Lemma 2.37 -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Cover
open Formula Minimum OMinimal

variable {S : OMinimal} {B : ℝ → Set ℝ}

/-- Lemma 2.37 (pre:cover). A definable plane set tests membership in a
single fiber with two polynomial parameters. -/
theorem fiber_test_mem (hd : S.DefSet {z : Point 2 | z 1 ∈ B (z 0)})
    {k : ℕ} (hk : 0 < k) {x u : Point k → ℝ} (hx : Term x) (hu : Term u) :
    Test S (fun z ↦ u z ∈ B (x z)) := by
  exact (hx.single.cat hu.single).mem hk (by decide : 0 < 2) hd

/-- Lemma 2.37 (pre:cover). Polynomial test of proximity, with the
tolerance included among the variables. -/
theorem fiber_test_dist {k : ℕ} (S : OMinimal) {x y ε : Point k → ℝ}
    (hx : Term x) (hy : Term y) (hε : Term ε) :
    Test S (fun z ↦ |x z - y z| < ε z) := by
  simp only [abs_sub_lt_iff]
  exact ((hx.sub hy).lt hε S).conj ((hy.sub hx).lt hε S)

/-- Lemma 2.37 (pre:cover). One direction of the proximity test between
two vertical fibers. -/
theorem fiber_test_close (hd : S.DefSet {z : Point 2 | z 1 ∈ B (z 0)})
    {k : ℕ} (hk : 0 < k) {x t ε : Point k → ℝ}
    (hx : Term x) (ht : Term t) (hε : Term ε) :
    Test S (fun z ↦ ∀ u ∈ B (x z), ∃ v ∈ B (t z), |u - v| < ε z) := by
  apply all_reals hk
  apply both (fiber_test_mem hd (Nat.succ_pos k) (hx.lift 1) (second k 1 0))
  apply exists_real (Nat.succ_pos k)
  have hv := second (k + 1) 1 0
  exact (fiber_test_mem hd (Nat.succ_pos _) ((ht.lift 1).lift 1) hv).conj
    (fiber_test_dist S ((second k 1 0).lift 1) hv ((hε.lift 1).lift 1))

#print axioms fiber_test_mem
#print axioms fiber_test_dist
#print axioms fiber_test_close

/-- Lemma 2.37 (pre:cover). Two-sided variation of vertical fibers has
a first-order epsilon-delta test. -/
theorem fiber_good_def (hd : S.DefSet {z : Point 2 | z 1 ∈ B (z 0)}) :
    Test S (fun z : Point 1 ↦ ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 (z 0),
      (∀ u ∈ B (z 0), ∃ v ∈ B t, |u - v| < ε) ∧
      (∀ v ∈ B t, ∃ u ∈ B (z 0), |u - v| < ε)) := by
  simp only [Metric.eventually_nhds_iff_ball, Metric.mem_ball, Real.dist_eq]
  apply all_reals one_pos
  apply both ((Formula.const 0).lt (second 1 1 0) S)
  apply exists_real (by decide)
  apply Test.conj ((Formula.const 0).lt (second 2 1 0) S)
  apply all_reals (by decide)
  have hx := (((coord (0 : Fin 1)).lift 1).lift 1).lift 1
  have hε := ((second 1 1 0).lift 1).lift 1
  have hδ := (second 2 1 0).lift 1
  have ht := second 3 1 0
  apply both (fiber_test_dist S ht hx hδ)
  apply Test.conj (fiber_test_close hd (by decide) hx ht hε)
  apply iff_test (fiber_test_close hd (by decide) ht hx hε)
  intro z
  simp only [abs_sub_comm]

#print axioms fiber_good_def

/-- Lemma 2.37 (pre:cover). A cofinite subset of the real line is
definable with the omitted points as parameters. -/
theorem fiber_cofinite_def (S : OMinimal) {V : Set ℝ} (hV : Vᶜ.Finite) :
    Test S (fun z : Point 1 ↦ z 0 ∈ V) := by
  let := hV.to_subtype
  apply iff_test (Test.all (fun p : ↥(Vᶜ : Set ℝ) ↦ fun z : Point 1 ↦ z 0 ≠ p.val)
    (fun p ↦ ((coord 0).eq (Formula.const p.val) S).neg))
  intro z
  constructor
  · intro h
    by_contra hn
    exact h ⟨z 0,hn⟩ rfl
  · rintro h p hp
    exact p.property (hp ▸ h)

/-- Lemma 2.37 (pre:cover). A dense definable subset of the line has
finite complement, since no convex piece of its complement can contain
two distinct points. -/
theorem fiber_dense_cofinite {U : Set ℝ} (hd : Dense U)
    (hu : FiniteConvexUnion Uᶜ) : Uᶜ.Finite := by
  obtain ⟨T,hT,hc,he⟩ := hu
  rw [← he]
  apply hT.sUnion
  intro C hC
  have hs : C ⊆ Uᶜ := he ▸ subset_sUnion_of_mem hC
  have hle (x y : ℝ) (hx : x ∈ C) (hy : y ∈ C) : x ≤ y := by
    by_contra! h
    obtain ⟨t,ht,ht'⟩ := hd.inter_open_nonempty (Ioo y x) isOpen_Ioo (nonempty_Ioo.mpr h)
    exact hs ((hc C hC).ordConnected.out hy hx (Ioo_subset_Icc_self ht)) ht'
  exact (show C.Subsingleton from
    fun x hx y hy ↦ le_antisymm (hle x y hx hy) (hle y x hy hx)).finite

/-- Lemma 2.37 (pre:cover). A natural-valued function locally constant
on a cofinite union of finitely many convex sets has finite range. -/
theorem fiber_finite_range {U : Set ℝ} (hu : FiniteConvexUnion U) (hfin : Uᶜ.Finite)
    {c : ℝ → ℕ} (hc : ∀ x ∈ U, ∀ᶠ t in 𝓝 x, c t = c x) : (range c).Finite := by
  obtain ⟨T,hT,hcv,he⟩ := hu
  have hf : (⋃ I ∈ T, c '' I).Finite := by
    apply hT.biUnion
    intro I hI
    have hs : I ⊆ U := he ▸ subset_sUnion_of_mem hI
    have hcont : ContinuousOn c I := by
      intro x hx
      have hd : ContinuousAt c x := continuousAt_const.congr_of_eventuallyEq (hc x (hs hx))
      exact hd.continuousWithinAt
    exact ((hcv I hI).isPreconnected.image c hcont).subsingleton.finite
  apply (hf.union (hfin.image c)).subset
  rintro _ ⟨x,rfl⟩
  by_cases hx : x ∈ U
  · obtain ⟨I,hI,hxI⟩ := (show x ∈ ⋃₀ T by rwa [he])
    exact Or.inl (mem_biUnion hI (mem_image_of_mem _ hxI))
  · exact Or.inr (mem_image_of_mem _ hx)

#print axioms fiber_cofinite_def
#print axioms fiber_dense_cofinite
#print axioms fiber_finite_range

/-- Lemma 2.37 (pre:cover), alternative argument for planar sets with
finite fibers. Local boundedness and separation off a finite exceptional
set and finiteness of the rational test frontiers yield a uniform bound. -/
theorem planar_uniform (hd : S.DefSet {z : Point 2 | z 1 ∈ B (z 0)})
    (hf : ∀ x, (B x).Finite)
    (hr : ∃ V : Set ℝ, IsOpen V ∧ Vᶜ.Finite ∧ ∀ x ∈ V, ∃ R : ℝ, 0 < R ∧
      ∀ᶠ t in 𝓝 x, (∀ u ∈ B t, |u| ≤ R) ∧ ∀ u ∈ B t, ∀ v ∈ B t, u ≠ v → 1 ≤ R * |u - v|)
    (ht : ∀ a b : ℚ, (frontier {x | (B x ∩ Ioo (a : ℝ) b).Nonempty}).Finite) :
    ∃ N : ℕ, ∀ x, (B x).ncard ≤ N := by
  obtain ⟨V,hV,hfin,hR⟩ := hr
  let G := {x | ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 x,
      (∀ u ∈ B x, ∃ v ∈ B t, |u - v| < ε) ∧ (∀ v ∈ B t, ∃ u ∈ B x, |u - v| < ε)}
  have hdense : V ⊆ closure G := good_fiber hV (fun x _ ↦ hf x) hR ht
  have hall : Dense (V ∩ G) := by
    have h₁ : V ⊆ closure (V ∩ G) := fun _ hx ↦ hV.inter_closure ⟨hx,hdense hx⟩
    have h₂ : Dense V := by
      let := hfin.to_subtype
      have h : Dense (⋂ y : ↥(Vᶜ : Set ℝ), ({(y : ℝ)}ᶜ : Set ℝ)) :=
        dense_iInter_of_isOpen (fun _ ↦ isOpen_compl_singleton) (fun _ ↦ dense_compl_singleton _)
      apply h.mono
      intro x hx
      by_contra hn
      exact (mem_iInter.mp hx ⟨x,hn⟩) rfl
    exact fun x ↦ closure_minimal h₁ isClosed_closure (h₂ x)
  have hgood : Test S (fun z : Point 1 ↦ z 0 ∈ V ∩ G) :=
    (fiber_cofinite_def S hfin).conj (fiber_good_def hd)
  have hp : FiniteConvexUnion (V ∩ G) := S.line ((S.defSet_pos one_pos _).mp hgood)
  have hq : FiniteConvexUnion (V ∩ G)ᶜ := S.line ((S.defSet_pos one_pos _).mp hgood.neg)
  have hrange := fiber_finite_range hp (fiber_dense_cofinite hall hq) (c := fun x ↦ (B x).ncard)
    (fun _ hx ↦ fiber_card hV (fun y _ ↦ hf y) hR hx.1 hx.2)
  obtain ⟨N,hN⟩ := hrange.bddAbove
  exact ⟨N,fun x ↦ hN (mem_range_self x)⟩

#print axioms planar_uniform

end DefinableGradient.Cover
