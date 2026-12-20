module

public import DefinableGradient.BlockRanks
public import DefinableGradient.BlockRotate
public import DefinableGradient.FourthCoordinate
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-!
# The graph position tends to the origin

Theorem 2.22 (nri:block), eq:return-origin. The chart is interpreted in
the rotated local flow with the same time filter, before any restriction.
-/

@[expose] public section
noncomputable section
open Set
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.NormalChart
open Time

/-- Theorem 2.22 (eq:return-origin), vanishing of the normal coordinate
by contraction of the final coordinate projection. -/
theorem Normal.normal_limit (D : Normal) : HasLimit D.𝓓 D.𝓙 D.n 0 := by
  intro ε hε
  refine D.time.upward (D.vanishing ε hε) ?_ (fun _ ht ↦ D.time.domain D.visits.1 ht.1)
  rintro t ⟨ht, hx⟩
  refine ⟨ht, ?_⟩
  rw [sub_zero] at hx ⊢
  refine lt_of_le_of_lt ?_ hx
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Fourth.norm_cat]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Theorem 2.22 (eq:return-origin), the zero-dimensional base is a point.
The matrix of the normal correction is constant along the visited times. -/
theorem Normal.zero_origin (D : Normal) (hm : D.m = 0) :
    HasLimit D.𝓓 D.𝓙 (D.P ∘ D.B) 0 := by
  have hz (y : Point D.m) : y = 0 := by
    ext i
    have := i.isLt
    omega
  have hn : D.U.Nonempty := by
    have hne : D.𝓙.Nonempty := ne_empty_iff_nonempty.mp fun he ↦
      D.time.proper (he ▸ D.visits.1)
    obtain ⟨t, ht⟩ := hne
    exact ⟨D.B t, (D.tube.1 (D.coords t ht).1).1⟩
  have hu : D.U = {0} := by
    obtain ⟨y, hy⟩ := hn
    exact eq_singleton_iff_unique_mem.mpr ⟨hz y ▸ hy, fun x _ ↦ hz x⟩
  apply origin_of_normal_vanishing
  intro ε hε
  let A := (Matrix.toEuclideanLin (D.N 0)).toContinuousLinearMap
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (A.continuous.continuousAt (x := 0)) ε hε
  refine D.time.upward (D.normal_limit δ hδ) ?_ (fun _ ht ↦ D.time.domain D.visits.1 ht.1)
  rintro t ⟨ht, ht'⟩
  have hBt : D.B t ∈ D.U := (D.tube.1 (D.coords t ht).1).1
  rw [hu, mem_singleton_iff] at hBt
  refine ⟨ht, ?_⟩
  dsimp only
  rw [hBt, ← dist_eq_norm]
  have h := hd (show dist (D.n t) 0 < δ by rwa [dist_eq_norm])
  rw [map_zero] at h
  exact h

#print axioms Normal.normal_limit
#print axioms Normal.zero_origin

/-- Lemma 3.6(i) (lem:width-restriction). The origin assertion is
independent of the auxiliary width function. -/
def WidthOriginStatement : Prop :=
  ∀ C : Normal, 1 ≤ C.m → 0 ∉ C.U →
    ∀ (δ : Point C.m → ℝ) (H η : ℝ), 1 ≤ H → Collar C δ η →
    (∀ y ∈ C.U, δ y * ‖fderiv ℝ C.N y‖ ≤ H) →
    HasLimit C.𝓓 C.𝓙 (C.P ∘ C.B) 0

/-- Theorem 2.22 (eq:return-origin), specialize the full statement of
Lemma 3.6 to the positive definable width one. -/
theorem width_origin_of_restriction (hw : WidthRestrictionStatement) :
    WidthOriginStatement := by
  intro C hm h0 δ H η hH hc hN
  have ha : C.S.DefScalar C.U (fun _ ↦ 1) :=
    C.S.defConst (n := ⟨C.m, hm⟩) (m := 1) C.base.2 (singletonCoord 1)
  exact (hw C hm h0 δ H η hH hc hN (fun _ ↦ 1) (fun _ _ ↦ one_pos) ha).1

#print axioms WidthOriginStatement
#print axioms width_origin_of_restriction

end DefinableGradient.NormalChart

namespace DefinableGradient.BlockRanks.ReducedChart
open NormalChart Time

/-- Theorem 2.22 (eq:return-origin), the cutoff by 1 is inactive because
the origin is in the complement and the graph lies in the unit ball. -/
theorem true_distance (C : ReducedChart) (hm : 1 ≤ C.m)
    (y : Point C.m) (hy : y ∈ C.chart.U) :
    C.chart.δ y = Metric.infDist y C.chart.Uᶜ := by
  have h0 : (0 : Point C.m) ∈ C.chart.Uᶜ := C.chart.origin hm
  have hle : Metric.infDist y C.chart.Uᶜ ≤ 1 := by
    have h := C.chart.position.2.2 hy
    rw [Metric.mem_ball, dist_zero_right, C.chart.graph_eq y hy] at h
    have hin := (Fourth.norm_first _ _).trans h.le
    exact (Metric.infDist_le_dist_of_mem h0).trans (by
      rw [dist_zero_right]
      exact hin.trans C.flow.hε.2)
  rw [C.chart.dist_eq y hy]
  have hbd : BddBelow (insert 1 ((fun u ↦ ‖y - u‖) '' C.chart.Uᶜ)) := by
    refine ⟨0, ?_⟩
    rintro _ (rfl | ⟨u, _, rfl⟩)
    · exact zero_le_one
    · exact norm_nonneg _
  apply le_antisymm
  · apply (Metric.le_infDist ⟨0, h0⟩).mpr
    intro u hu
    rw [dist_eq_norm]
    exact csInf_le hbd (Or.inr ⟨u, hu, rfl⟩)
  · apply le_csInf (insert_nonempty _ _)
    rintro _ (rfl | ⟨u, hu, rfl⟩)
    · exact hle
    · dsimp only
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hu

/-- Theorem 2.22 (eq:return-chart-bounds), retain the term involving DN. -/
theorem frame_bound (C : ReducedChart) (y : Point C.m) (hy : y ∈ C.chart.U) :
    C.chart.δ y * ‖fderiv ℝ C.chart.N y‖ ≤ C.chart.H := by
  have hd := (C.chart.distance.2 hy).1
  have h := C.chart.control y hy
  exact le_trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hd.le).trans
    (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _)))) h

/-- Theorem 2.22 (eq:return-collar), the entire zero section lies in T. -/
theorem zero_section (C : ReducedChart) :
    C.chart.U ×ˢ {(0 : Point C.k)} ⊆ C.chart.T := by
  rintro ⟨y, v⟩ ⟨hy, hv⟩
  change v = 0 at hv
  subst v
  exact C.chart.collar y hy 0 (by
    rw [norm_zero]
    exact mul_pos C.chart.bounds.2.1 (C.chart.distance.2 hy).1)

#print axioms true_distance
#print axioms frame_bound
#print axioms zero_section

/-- Theorem 2.22 (eq:return-rotation), retain the complete data of
Setting 2.50 for the rotated chart. The two radii are both the norm of n. -/
def make_normal (C : ReducedChart)
    {𝓙 : Set ℝ} {B : ℝ → Point C.m} {n : ℝ → Point C.k}
    (hJ : 𝓙 ∈ C.chart.𝓓) (he : 𝓙 = C.J ∩ (C.chart.R ∘ C.x) ⁻¹' C.chart.V)
    (hc : ContDiffOn ℝ 1 (fun t ↦ (B t, n t)) 𝓙)
    (ht : MapsTo (fun t ↦ (B t, n t)) 𝓙 C.chart.T)
    (hi : ∀ t ∈ 𝓙, (B t, n t) = C.chart.invΦ (C.chart.R (C.x t)))
    (htype : CompleteOpenType C.S C.J C.chart.𝓓 𝓙 B)
    (hclear : Clearance C.S C.chart.𝓓 𝓙 B (fun t ↦ ‖n t‖))
    (hvan : HasLimit C.chart.𝓓 𝓙 (fun t ↦ concatenate (B t) (n t)) 0)
    {M : Point (dim C.m C.k) → Mat (dim C.m C.k)}
    (hf : LocalFlow C.S (dim C.m C.k) C.L C.ε C.β M (C.chart.R '' C.Ω)
      (C.F ∘ C.chart.R.symm) (fun z ↦ -metricGradient M (C.F ∘ C.chart.R.symm) z)
      C.J (C.chart.R ∘ C.x)) (hme : EqOn C.chart.M (M ∘ C.chart.P) C.chart.U) :
    Normal where
  m := C.m
  k := C.k
  S := C.S
  L := C.L
  ε := C.ε
  β := C.β
  M := M
  Ω := C.chart.R '' C.Ω
  F := C.F ∘ C.chart.R.symm
  X := fun z ↦ -metricGradient M (C.F ∘ C.chart.R.symm) z
  J := C.J
  x := C.chart.R ∘ C.x
  flow := hf
  𝓓 := C.chart.𝓓
  time := C.chart.maximal.toIsTimeFilter
  U := C.chart.U
  base := ⟨C.chart.domains.1, C.chart.domains.2.1⟩
  h := C.chart.h
  graph := ⟨C.chart.graph.2.1.of_le (by norm_num), C.chart.graph.1, C.chart.graph.2.2⟩
  N := C.chart.N
  frame := ⟨C.chart.frame.2.of_le (by norm_num), C.chart.frame.1⟩
  P := C.chart.P
  position := ⟨C.chart.position.2.2, C.chart.graph_eq⟩
  g := C.chart.g
  metric := by
    intro y hy
    rw [C.chart.base_eq y hy, hme hy]
    rfl
  normalFrame := by
    intro y hy
    have h := C.chart.frame_eq y hy
    rw [hme hy] at h
    exact h
  T := C.chart.T
  tube := ⟨C.chart.domains.2.2.2.1, C.chart.domains.2.2.1, C.chart.domains.2.2.2.2.1,
    C.zero_section⟩
  V := C.chart.V
  openV := C.chart.domains.2.2.2.2.2.1
  Φ := C.chart.Φ
  invΦ := C.chart.invΦ
  chart := ⟨C.chart.chart.2.of_le (by norm_num), C.chart.inverse.2.2.2.2.of_le (by norm_num),
    C.chart.inverse.1, C.chart.inverse.2.1, C.chart.inverse.2.2.1, C.chart.inverse.2.2.2.1⟩
  expression := C.chart.affine
  𝓙 := 𝓙
  visits := ⟨hJ, he⟩
  B := B
  n := n
  coords := fun t h ↦ ⟨ht h, hi t h⟩
  complete := htype
  clearance := hclear
  vanishing := hvan
  r := fun t ↦ ‖n t‖
  ρ := fun t ↦ ‖n t‖
  radii := ⟨hc.continuousOn.snd.norm, hc.continuousOn.snd.norm, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  ω := fun t ↦ ‖n t‖⁻¹ • n t
  direction := fun _ _ ↦ rfl

#print axioms make_normal

/-- Theorem 2.22 (nri:block), eq:return-origin. For a positive-dimensional
base, apply Lemma 3.6(i). In dimension zero use
the point case and the vanishing normal correction directly. -/
theorem origin_of_width (C : ReducedChart) (hw : WidthOriginStatement)
    {𝓙 : Set ℝ} {B : ℝ → Point C.m} {n : ℝ → Point C.k}
    (hJ : 𝓙 ∈ C.chart.𝓓) (he : 𝓙 = C.J ∩ (C.chart.R ∘ C.x) ⁻¹' C.chart.V)
    (hc : ContDiffOn ℝ 1 (fun t ↦ (B t, n t)) 𝓙)
    (ht : MapsTo (fun t ↦ (B t, n t)) 𝓙 C.chart.T)
    (hi : ∀ t ∈ 𝓙, (B t, n t) = C.chart.invΦ (C.chart.R (C.x t)))
    (htype : CompleteOpenType C.S C.J C.chart.𝓓 𝓙 B)
    (hclear : Clearance C.S C.chart.𝓓 𝓙 B (fun t ↦ ‖n t‖))
    (hvan : HasLimit C.chart.𝓓 𝓙 (fun t ↦ concatenate (B t) (n t)) 0) :
    HasLimit C.chart.𝓓 𝓙 (C.chart.P ∘ B) 0 := by
  obtain ⟨M, hn, hf⟩ := rotate_local C.flow C.chart.R
  let D := C.make_normal hJ he hc ht hi htype hclear hvan hf (C.chart.rotated_metric hn)
  rcases Nat.eq_zero_or_pos C.m with hm | hm
  · exact D.zero_origin hm
  have hcollar : Collar D C.chart.δ C.chart.η :=
    ⟨fun y hy ↦ ⟨(C.chart.distance.2 hy).1, C.true_distance hm y hy⟩,
      C.chart.bounds.2, C.chart.collar⟩
  exact hw D hm (C.chart.origin hm) C.chart.δ C.chart.H C.chart.η C.chart.bounds.1
    hcollar C.frame_bound

/-- Theorem 2.22 (eq:return-origin), the source application of Lemma 3.6. -/
theorem origin (C : ReducedChart) (hw : WidthRestrictionStatement)
    {𝓙 : Set ℝ} {B : ℝ → Point C.m} {n : ℝ → Point C.k}
    (hJ : 𝓙 ∈ C.chart.𝓓) (he : 𝓙 = C.J ∩ (C.chart.R ∘ C.x) ⁻¹' C.chart.V)
    (hc : ContDiffOn ℝ 1 (fun t ↦ (B t, n t)) 𝓙)
    (ht : MapsTo (fun t ↦ (B t, n t)) 𝓙 C.chart.T)
    (hi : ∀ t ∈ 𝓙, (B t, n t) = C.chart.invΦ (C.chart.R (C.x t)))
    (htype : CompleteOpenType C.S C.J C.chart.𝓓 𝓙 B)
    (hclear : Clearance C.S C.chart.𝓓 𝓙 B (fun t ↦ ‖n t‖))
    (hvan : HasLimit C.chart.𝓓 𝓙 (fun t ↦ concatenate (B t) (n t)) 0) :
    HasLimit C.chart.𝓓 𝓙 (C.chart.P ∘ B) 0 :=
  C.origin_of_width (width_origin_of_restriction hw) hJ he hc ht hi htype hclear hvan

#print axioms origin_of_width
#print axioms origin

end DefinableGradient.BlockRanks.ReducedChart
