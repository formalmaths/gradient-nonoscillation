module

public import DefinableGradient.ReturnExclusionEndProjections

/-! # Convergence of the projected endpoint data -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion.End
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable {m k l n : ℕ}
local notation "δ" => (1 + (k + (m + k)))

variable {O : Set (Point m)} {b r : ℝ} {y : Point m}

/-- Proposition 6.8 (prop:return, eq:return-band-end). Project
the derivative convergence to an individual component. -/
theorem projected {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {G : Point m × ℝ → Point l} {L : Point m → Point l}
    (π : Point l →L[ℝ] B) (hd : ∀ s ∈ Ioo 0 b, DifferentiableAt ℝ (fun x ↦ G (x, s)) y)
    (hL : DifferentiableAt ℝ L y)
    (hl : Tendsto (fun s ↦ ‖fderiv ℝ (fun x ↦ G (x, s)) y - fderiv ℝ L y‖)
      (𝓝[Ioo 0 b] r) (𝓝 0)) :
    Tendsto (fun s ↦ fderiv ℝ (fun x ↦ π (G (x, s))) y)
      (𝓝[Ioo 0 b] r) (𝓝 (fderiv ℝ (π ∘ L) y)) := by
  rw [(π.hasFDerivAt.comp y hL.hasFDerivAt).fderiv]
  have h := (ContinuousLinearMap.compL ℝ (Point m) (Point l) B π).continuous.tendsto
    (fderiv ℝ L y)
  apply (h.comp (tendsto_iff_norm_sub_tendsto_zero.mpr hl)).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (π.hasFDerivAt.comp y (hd s hs).hasFDerivAt).fderiv.symm

/-- Proposition 6.8 (prop:return, eq:return-band-end and
eq:return-trace-components). Joint extension of the three blocks and
the two base derivative limits in the band data. -/
theorem limits (F : Point m × ℝ → ℝ) (σ : Point m × ℝ → Point k)
    (h : Point m × ℝ → Point (m + k)) (L : Point m → Point δ)
    (ho : IsOpen O) (hy : y ∈ O) (hc : ContDiffOn ℝ 2 L O) :
    let H := O ×ˢ Ioo 0 b
    let G := fun t ↦ concatenate (singletonCoord (F t)) (concatenate (σ t) (h t))
    ContDiffOn ℝ 1 G H →
    Tendsto (fun t ↦ ‖G t - L y‖) (𝓝[H] (y, r)) (𝓝 0) →
    Tendsto (fun s ↦ ‖fderiv ℝ (fun x ↦ G (x, s)) y - fderiv ℝ L y‖)
      (𝓝[Ioo 0 b] r) (𝓝 0) →
    Tendsto (fun t ↦ (F t, σ t, h t)) (𝓝[H] (y, r))
      (𝓝 (energy m k (L y), position m k (L y), vectors m k (L y))) ∧
    Tendsto (fun s ↦ ‖gradient (fun z ↦ F (z, s)) y - gradient (energy m k ∘ L) y‖ +
      ‖fderiv ℝ (fun z ↦ σ (z, s)) y - fderiv ℝ (position m k ∘ L) y‖)
        (𝓝[Ioo 0 b] r) (𝓝 0) := by
  intro H G hG ht hl
  have he : (fun t ↦ energy m k (G t)) = F :=
    funext fun t ↦ (components (F t) (σ t) (h t)).1
  have hp : (fun t ↦ position m k (G t)) = σ :=
    funext fun t ↦ (components (F t) (σ t) (h t)).2.1
  have hv : (fun t ↦ vectors m k (G t)) = h :=
    funext fun t ↦ (components (F t) (σ t) (h t)).2.2
  constructor
  · have t := tendsto_iff_norm_sub_tendsto_zero.mpr ht
    have e := ((energy m k).continuous.tendsto _).comp t
    have p := ((position m k).continuous.tendsto _).comp t
    have v := ((vectors m k).continuous.tendsto _).comp t
    rw [← he,← hp,← hv]
    exact e.prodMk_nhds (p.prodMk_nhds v)
  have hd : ∀ s ∈ Ioo 0 b, DifferentiableAt ℝ (fun x ↦ G (x, s)) y :=
    fun s hs ↦ ((hG.contDiffAt ((ho.prod isOpen_Ioo).mem_nhds
      (show (y, s) ∈ H from ⟨hy,hs⟩))).differentiableAt one_ne_zero).comp
        (f := fun x ↦ (x, s)) (g := G) y
        (show DifferentiableAt ℝ (fun x : Point m ↦ (x, s)) y from
          differentiableAt_id.prodMk (differentiableAt_const s))
  have hL := (hc.contDiffAt (ho.mem_nhds hy)).differentiableAt (by norm_num)
  have e := projected (energy m k) hd hL hl
  have p := projected (position m k) hd hL hl
  have g := ((InnerProductSpace.toDual ℝ (Point m)).symm.continuous.tendsto _).comp e
  rw [← he,← hp]
  simpa only [zero_add,gradient,Function.comp_apply] using
    (tendsto_iff_norm_sub_tendsto_zero.mp g).add (tendsto_iff_norm_sub_tendsto_zero.mp p)

#print axioms projected
#print axioms limits

end DefinableGradient.Polar.Exclusion.End
