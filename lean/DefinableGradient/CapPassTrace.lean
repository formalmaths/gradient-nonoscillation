module

public import DefinableGradient.CapSpeedOriginal
public import Mathlib.Topology.Sequences

/-! # Small projections at finite endpoint traces -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Passage
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar
variable (D : ComparisonData) {y : Point (D.C.m + 1)} {r a b c : ℝ}
local notation "μ" => D.C.m + 1
local notation "κ₀" => D.C.k.val
local notation "V₀" => D.vEnd r y
local notation "P₀" => D.pEnd r y
local notation "t₀" => D.L.a y
local notation "L₀" => toEuclideanLin (D.R y)
local notation "R₀" => jacobian (D.σEnd r) y
local notation "Δ₀" => D.diff (D.E r)

/-- Lemma 5.15 (nri:cap:end, eq:cap-finite).
Off the infinite test the trace belongs to the open unit ball. -/
theorem finite_trace (hr : r ∈ ({0,D.radius} : Set ℝ)) (hy : y ∈ D.O) (hn : y ∉ D.infEnd r) :
    ‖D.hEnd r y‖ < 1 := by
  have h := (recover_band_original D.toBand y hy r hr).2.1
  exact h.lt_of_ne fun he ↦ hn ⟨hy,he⟩

/-- Lemma 5.15 (nri:cap:end, eq:cap-trace). Pass the small projection
of 5.13 to the endpoint along a sequence of small ratios. -/
theorem projection (hy : y ∈ D.B) (hr : r ∈ ({0,D.radius} : Set ℝ))
    (hc : r ∈ closure {s ∈ Ioo 0 D.radius | D.ratio y s ≤ 2 * D.b})
    (hn : y ∉ D.infEnd r) : t₀ * ‖L₀ V₀‖ ≤ D.Λ ^ 4 * D.b * ‖P₀‖ := by
  obtain ⟨s,hs,hs'⟩ := mem_closure_iff_seq_limit.mp hc
  have ho := (Square.domain D hy).1
  have ht : Tendsto (fun i ↦ (y,s i)) atTop (𝓝[D.O ×ˢ Ioo 0 D.radius] (y,r)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds hs',
      Eventually.of_forall fun i ↦ ⟨ho,(hs i).1⟩⟩
  have hh := ((recover_band_original D.toBand y ho r hr).2.2.2
    (finite_trace D hr ho hn)).1.comp ht
  have hv := (matrix_action_continuous.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := D.R y)).prodMk_nhds hh.fst_nhds)).norm.const_mul t₀
  have hw := hh.snd_nhds.fst_nhds.norm.const_mul (D.Λ ^ 4 * D.b)
  exact le_of_tendsto_of_tendsto hv hw
    (Eventually.of_forall fun i ↦ Downward.projection D hy (hs i).1 (hs i).2)

/-- Lemma 5.15 (nri:cap:end, eq:cap-end-norm). If the angular term
vanishes, invertibility forces the base term to vanish as well. -/
theorem angular_positive (hy : y ∈ D.B) (hr : r ∈ ({0,D.radius} : Set ℝ))
    (hn : y ∉ D.infEnd r) (hz : y ∉ D.zeroEnd r)
    (hp : t₀ * ‖L₀ V₀‖ ≤ D.Λ ^ 4 * D.b * ‖P₀‖) : 0 < ‖P₀‖ := by
  obtain ⟨ho,_,_,ht⟩ := Square.domain D hy
  have hs : D.radius / 2 ∈ Ioo 0 D.radius :=
    ⟨half_pos D.size.1,half_lt_self D.size.1⟩
  have hd := isUnit_iff_ne_zero.mpr (D.bounds y hy _ hs 0).1
  apply norm_pos_iff.mpr
  intro he
  rw [he,norm_zero,mul_zero] at hp
  have h : L₀ V₀ = 0 :=
    norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hp ht)
  have hh := congrArg (toEuclideanLin (D.R y)⁻¹) h
  rw [← Rotation.act_mul,nonsing_inv_mul _ hd,Rotation.act_one,map_zero] at hh
  apply hz
  refine ⟨⟨ho,hn⟩,?_⟩
  rw [(D.trace r hr y ho).2.2,CapData.cost,hh,he]
  simp

#print axioms finite_trace
#print axioms projection
#print axioms angular_positive

end DefinableGradient.Bands.Passage
