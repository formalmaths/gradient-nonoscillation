module

public import DefinableGradient.CapPassSlope

/-! # Approach to contact from the interior of the band -/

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
local notation "ε₀" => (1 - 2 * r / D.radius)

/-- Lemma 5.15 (nri:cap:end, eq:cap-passage). The signed ray
enters the open band. Continuity at the opposite endpoint graph
preserves the other strict inequality. -/
theorem inside (hr : r ∈ ({0,D.radius} : Set ℝ))
    (hi : Icc a b ⊆ D.J) (hc : c ∈ Icc a b) (he : Δ₀ c = 0)
    {γ : ℝ} (hg : 0 < γ) (hs : ∀ t ∈ Ioo 0 γ, c + ε₀ * t ∈ Icc a b ∧ 0 < ε₀ * Δ₀ (c + ε₀ * t)) :
    c ∈ closure {t ∈ Icc a b | D.C.energy t ∈ Ioo (D.E 0 (D.C.Q t)) (D.E D.radius (D.C.Q t))} := by
  have ht := (location D (hi hc)).1
  have hgap := (D.labels _ ht.2).1
  have hlim : Tendsto (fun t : ℝ ↦ c + ε₀ * t) (𝓝[>] 0) (𝓝 c) := by
    have h : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero,add_zero] using (h.const_mul ε₀).const_add c
  have hcont (u) (hu : u ∈ ({0,D.radius} : Set ℝ)) :
      ContinuousAt (D.diff (D.E u)) c :=
    (regular D hu).2.continuousOn.continuousAt ((regular D hu).1.mem_nhds ht)
  have hE : D.C.energy c = D.E r (D.C.Q c) := sub_eq_zero.mp he
  apply mem_closure_of_tendsto hlim
  rcases sign D hr with ⟨h,hε⟩|⟨h,hε⟩
  · have hn : D.diff (D.E D.radius) c < 0 := sub_neg.mpr (hE.trans_lt (h.symm ▸ hgap))
    have hev := ((hcont D.radius (by simp)).tendsto.comp hlim).eventually (gt_mem_nhds hn)
    filter_upwards [Ioo_mem_nhdsGT hg,hev] with t ht' h'
    obtain ⟨hm,hp⟩ := hs t ht'
    have hp' : 0 < D.diff (D.E 0) (c + ε₀ * t) := by
      have hh : 0 < Δ₀ (c + ε₀ * t) := by
        rw [hε,one_mul] at hp
        rwa [hε]
      exact hh.trans_eq (congrArg (fun u ↦ D.diff (D.E u) (c + ε₀ * t)) h)
    exact ⟨hm,sub_pos.mp hp',sub_neg.mp h'⟩
  · have hn : 0 < D.diff (D.E 0) c := sub_pos.mpr (by rw [hE,h]; exact hgap)
    have hev := ((hcont 0 (by simp)).tendsto.comp hlim).eventually (lt_mem_nhds hn)
    filter_upwards [Ioo_mem_nhdsGT hg,hev] with t ht' h'
    obtain ⟨hm,hp⟩ := hs t ht'
    have hp' : D.diff (D.E D.radius) (c + ε₀ * t) < 0 := by
      have hh : Δ₀ (c + ε₀ * t) < 0 := by
        rw [hε,neg_one_mul,neg_pos] at hp
        rwa [hε]
      exact (congrArg (fun u ↦ D.diff (D.E u) (c + ε₀ * t)) h.symm).trans_lt hh
    exact ⟨hm,sub_pos.mp h',sub_neg.mp hp'⟩

#print axioms inside

end DefinableGradient.Bands.Passage
