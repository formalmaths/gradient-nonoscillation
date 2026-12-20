module

public import DefinableGradient.BlockOrigin
public import DefinableGradient.BlockRestrict
public import DefinableGradient.BlockUniform
public import DefinableGradient.Excursions

/-!
# Theorem 2.22 (nri:block), pass from the least failing rank to Setting 4.1

All chart data are restricted to the half-radius region. The bound at the previous
rank is applied in the orthogonal coordinates provided by Proposition 2.52.
-/

@[expose] public section
noncomputable section
open Set
open scoped Matrix.Norms.L2Operator

namespace DefinableGradient.BlockRanks.ReducedChart
open NormalChart Time

variable (C : ReducedChart)

/-- Theorem 2.22 (eq:return-chart-uniform), transfer the metric derivative bound
using equality on the open base and the larger constant. -/
theorem metric_bound {M : Point (dim C.m C.k) → Mat (dim C.m C.k)}
    (hme : EqOn C.chart.M (M ∘ C.chart.P) C.chart.U)
    {K : ℝ} (hK : C.chart.H ≤ K) (u : Point C.m) (hu : u ∈ C.W \ {0}) :
    ‖fderiv ℝ (M ∘ C.chart.P) u‖ ≤ K * ‖u‖ ^ ((C.β : ℝ) - 1) := by
  have he := hme.eventuallyEq_of_mem (C.chart.domains.1.mem_nhds hu.1.1)
  rw [← he.fderiv_eq]
  exact (C.chart.derivative u ⟨hu.1.1, hu.2⟩).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (norm_nonneg _) _))

/-- Theorem 2.22 (eq:return-restricted), Setting 2.50 on the smaller base. -/
def restricted_normal {D : Set ℝ} {B : ℝ → Point C.m} {n : ℝ → Point C.k}
    (hD : D ∈ C.chart.𝓓) (he : D = C.J ∩ (C.chart.R ∘ C.x) ⁻¹' C.V')
    (hcoord : ∀ t ∈ D, (B t, n t) ∈ C.T' ∧
      (B t, n t) = C.chart.invΦ (C.chart.R (C.x t)))
    (hc : ContinuousOn n D) (hb : CompleteOpenType C.S C.J C.chart.𝓓 D B)
    (hcl : Clearance C.S C.chart.𝓓 D B (fun t ↦ ‖n t‖))
    (hv : HasLimit C.chart.𝓓 D (fun t ↦ concatenate (B t) (n t)) 0)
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
  U := C.W
  base := ⟨C.open_W, C.def_W⟩
  h := C.chart.h
  graph := by
    obtain ⟨L, hL⟩ := C.chart.graph.2.2
    exact ⟨(C.chart.graph.2.1.mono (show C.W ⊆ C.chart.U from fun _ hu ↦ hu.1)).of_le (by norm_num),
      C.restrict_map C.chart.graph.1, L, hL.mono (show C.W ⊆ C.chart.U from fun _ hu ↦ hu.1)⟩
  N := C.chart.N
  frame := ⟨(C.chart.frame.2.mono (show C.W ⊆ C.chart.U from fun _ hu ↦ hu.1)).of_le (by norm_num),
    C.restrict_map C.chart.frame.1⟩
  P := C.chart.P
  position := ⟨fun _ hu ↦ C.chart.position.2.2 hu.1, fun b hb ↦ C.chart.graph_eq b hb.1⟩
  g := C.chart.g
  metric := by
    intro u hu
    rw [C.chart.base_eq u hu.1, hme hu.1]
    rfl
  normalFrame := by
    intro u hu
    have h := C.chart.frame_eq u hu.1
    rw [hme hu.1] at h
    exact h
  T := C.T'
  tube := C.tube'
  V := C.V'
  openV := C.open_V'
  Φ := C.chart.Φ
  invΦ := C.chart.invΦ
  chart := C.chart'
  expression := fun z hz ↦ C.chart.affine z hz.1
  𝓙 := D
  visits := ⟨hD, he⟩
  B := B
  n := n
  coords := hcoord
  complete := hb
  clearance := hcl
  vanishing := hv
  r := fun t ↦ ‖n t‖
  ρ := fun t ↦ ‖n t‖
  radii := ⟨hc.norm, hc.norm, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  ω := fun t ↦ ‖n t‖⁻¹ • n t
  direction := fun _ _ ↦ rfl

#print axioms metric_bound
#print axioms restricted_normal

/-- Theorem 2.22 (nri:block), the exact data of Setting 4.1 from the chart
failure and the limit of the graph position in eq:return-origin. -/
theorem data_of_origin {D : Set ℝ} {B : ℝ → Point C.m} {n : ℝ → Point C.k}
    (hD : D ∈ C.chart.𝓓)
    (he : D = C.J ∩ (C.chart.R ∘ C.x) ⁻¹' C.chart.V)
    (hc : ContDiffOn ℝ 1 (fun t ↦ (B t, n t)) D)
    (hm : MapsTo (fun t ↦ (B t, n t)) D C.chart.T)
    (hi : ∀ t ∈ D, (B t, n t) = C.chart.invΦ (C.chart.R (C.x t)))
    (hb : CompleteOpenType C.S C.J C.chart.𝓓 D B)
    (hcl : Clearance C.S C.chart.𝓓 D B (fun t ↦ ‖n t‖))
    (hv : HasLimit C.chart.𝓓 D (fun t ↦ concatenate (B t) (n t)) 0)
    (hz : {t ∈ D | n t = 0} ∉ C.chart.𝓓)
    (hn : NoLimitingDirection C.chart.𝓓 D n)
    (hp : HasLimit C.chart.𝓓 D (C.chart.P ∘ B) 0) :
    Nonempty Excursions.Data := by
  obtain ⟨D', hD', he', hcoord, hc', hb', hcl', hv', hz', hn', hp'⟩ :=
    C.restrict_failure hD he hc hm hi hb hcl hv hz hn hp
  obtain ⟨M, hrot, hf⟩ := rotate_local C.flow C.chart.R
  have hme := C.chart.rotated_metric hrot
  let N := C.restricted_normal hD' he' hcoord hc' hb' hcl' hv' hf hme
  obtain ⟨K, hK, hchart⟩ := C.uniform
  have hk := C.atLeastTwo
  let j : ℕ+ := ⟨C.k.val - 1, by omega⟩
  have hj : j.val + 1 = C.k.val := Nat.sub_add_cancel C.k.property
  have hjk : j < C.k := show j.val < C.k.val from by omega
  have hsub : C.W ⊆ C.chart.U := fun _ hu ↦ hu.1
  refine ⟨{
    toNormal := N
    atLeastTwo := C.atLeastTwo
    j := j
    prev := hj
    leDim := show j.val ≤ C.m + C.k.val from
      (show j.val ≤ C.k.val from hjk.le).trans (Nat.le_add_left _ _)
    rank := rotate_rank (C.previous j hjk) C.chart.R
    A := C.chart.R '' C.A
    definable := rotate_defSet C.definable C.chart.R
    alternation := C.chart.maximal.unbounded
    maximal := C.chart.maximal.maximal
    nonzero := hz'
    directionFailure := hn'
    originAvoidance := fun h h0 ↦ C.chart.origin h (hsub h0)
    limit := hp'
    smoothH := (C.chart.graph.2.1.mono hsub).of_le (by norm_num)
    smoothN := (C.chart.frame.2.mono hsub).of_le (by norm_num)
    smoothM := ((C.chart.metrics.2.1.mono hsub).of_le (by norm_num)).congr
      (fun _ hu ↦ (hme (hsub hu)).symm)
    δ := C.Δ
    distance := fun b hb ↦ ⟨(C.distance b hb).1, rfl⟩
    H := K
    η := C.chart.η
    bounds := ⟨C.chart.bounds.1.trans hK, C.chart.bounds.2⟩
    collar := C.collar'
    chartBound := hchart
    metricBound := C.metric_bound hme hK }⟩

/-- Theorem 2.22 (nri:block), construct the exterior data by the manuscript's
application of Lemma 3.6(i) in positive base dimension. -/
theorem data (C : ReducedChart) (hw : WidthOriginStatement) : Nonempty Excursions.Data := by
  obtain ⟨D, hD, B, n, he, hc, hm, hi, hb, hcl, hv, hz, hn⟩ := C.chart.failure
  have hp := C.origin_of_width hw hD he hc hm hi hb hcl hv
  exact C.data_of_origin hD he hc hm hi hb hcl hv hz hn hp

#print axioms data_of_origin
#print axioms data

end DefinableGradient.BlockRanks.ReducedChart
