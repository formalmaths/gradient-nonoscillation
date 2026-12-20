module

public import DefinableGradient.ReturnExclusionFieldConstants
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), a common radius and finite cover by smaller caps -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)

open Bands ExteriorOrder

/-- Proposition 6.8 (prop:return), eq:return-radius. Once both
multiplicity bounds are fixed, choose a strictly positive common
radius satisfying both strict measure bounds. -/
theorem small_radius (n N : ℕ+) {γ b τ l : ℝ}
    (hg : 0 < γ) (hb : 0 < b) (ht : 0 < τ) (hl : 0 < l) :
    ∃ ρ ∈ Ioo (0 : ℝ) (1 / 25),
      (128 * (n.val : ℝ) + N.val) * ρ / γ < 1 / 25 ∧
      2 * (C.m + 1 : ℝ) * n.val * (l + 4 * N.val / τ) * ρ / b < 1 / 25 := by
  let a := 128 * (n.val : ℝ) + N.val
  let c := 2 * (C.m + 1 : ℝ) * n.val * (l + 4 * N.val / τ)
  have hn : 0 < (n.val : ℝ) := by exact_mod_cast n.pos
  have ha : 0 < a := by unfold a; positivity
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨ρ,hρ,hr⟩ := exists_between (show 0 < min (1 / 25)
      (min (1 / 25 * γ / a) (1 / 25 * b / c)) by positivity)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hr
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  exact ⟨ρ,⟨hρ,h₁⟩,(div_lt_iff₀ hg).mpr ((lt_div_iff₀' ha).mp h₃),
    (div_lt_iff₀ hb).mpr ((lt_div_iff₀' hc).mp h₄)⟩

#print axioms small_radius

/-- Proposition 6.8 (prop:return), eq:return-radius. Cover the compact
unit sphere by open balls of radius ρ/4. The corresponding closed
caps still cover it and the parameter radius is ρ. -/
theorem quarter_cover (D : CapData) {ρ : ℝ} (hr : ρ ∈ Ioo (0 : ℝ) (1 / 25)) :
    ∃ S : Set (Point D.C.k × ℝ), S.Finite ∧ S.Nonempty ∧ S ⊆ D.parameters ∧
      (∀ ν ∈ S, ν.2 = ρ) ∧ unitSet D.C = ⋃ ν ∈ S, D.capAt (ν.1, ν.2 / 4) := by
  obtain ⟨⟨v,hv⟩,hk,_⟩ := unit_data D.C
  have hp : 0 < ρ / 4 := div_pos hr.1 (by norm_num)
  have hh : unitSet D.C ⊆ ⋃ z ∈ unitSet D.C, Metric.ball z (ρ/4) :=
    fun z hz ↦ mem_iUnion₂.mpr ⟨z,hz,Metric.mem_ball_self hp⟩
  obtain ⟨Y,hY,hf,hc⟩ := hk.elim_finite_subcover_image
    (b := unitSet D.C) (c := fun z ↦ Metric.ball z (ρ/4)) (fun _ _ ↦ Metric.isOpen_ball) hh
  obtain ⟨w,hw,_⟩ := mem_iUnion₂.mp (hc hv)
  let p := fun z : Point D.C.k ↦ (z,ρ)
  refine ⟨p '' Y,hf.image _,⟨p w,mem_image_of_mem p hw⟩,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨hY hz,hr.1,hr.2.trans (by norm_num)⟩
  · rintro _ ⟨_,_,rfl⟩
    rfl
  · ext z
    constructor
    · intro hz
      obtain ⟨w,hw,hzw⟩ := mem_iUnion₂.mp (hc hz)
      rw [Metric.mem_ball,dist_eq_norm] at hzw
      exact mem_iUnion₂.mpr ⟨p w,mem_image_of_mem p hw,hz,hzw.le⟩
    · intro hz
      obtain ⟨ν,_,hu,_⟩ := mem_iUnion₂.mp hz
      exact hu

#print axioms quarter_cover

/-- Proposition 6.8 (prop:return), eq:return-radius. The same finite
nonempty family and radius work for the two measure bounds. -/
theorem radius_selection (D : CapData) (n N : ℕ+) {γ b τ l : ℝ}
    (hg : 0 < γ) (hb : 0 < b) (ht : 0 < τ) (hl : 0 < l) :
    ∃ ρ ∈ Ioo (0 : ℝ) (1 / 25), ∃ S : Set (Point D.C.k × ℝ),
      S.Finite ∧ S.Nonempty ∧ S ⊆ D.parameters ∧ (∀ ν ∈ S, ν.2 = ρ) ∧
      (128 * (n.val : ℝ) + N.val) * ρ / γ < 1 / 25 ∧
      2 * (D.C.m + 1 : ℝ) * n.val * (l + 4 * N.val / τ) * ρ / b < 1 / 25 ∧
      {z : Point D.C.k | ‖z‖ = 1} = ⋃ ν ∈ S, D.capAt (ν.1, ν.2 / 4) := by
  obtain ⟨ρ,hρ,h₁,h₂⟩ := small_radius D.C n N hg hb ht hl
  obtain ⟨S,hf,hn,hs,hr,hc⟩ := quarter_cover D hρ
  exact ⟨ρ,hρ,S,hf,hn,hs,hr,h₁,h₂,hc⟩

#print axioms radius_selection

end DefinableGradient.Polar.Exclusion

