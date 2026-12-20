module

public import DefinableGradient.ReturnExclusionRegularPartials

/-! # The regularity of the comparison rows in the original polar coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

namespace Regular

open Bands.Separation Levels.WorkOrder

variable (D : CapData)
local notation "ℓ" => (D.C.m + 1)
variable {R : Point (D.C.m + 1) → Mat (D.C.m + 1)}
    {F : Point (D.C.m + 1) × ℝ → ℝ} {O : Set (Point (D.C.m + 1))}
    {ρ : ℝ}
local notation "J₀" => (Set.prod O (Ioo (0 : ℝ) ρ))
local notation "δ₀" => (fun z : Point ℓ × ℝ ↦ deriv (fun r ↦ F (Prod.fst z, r)) (Prod.snd z))
local notation "α₀" => (fun z : Point ℓ × ℝ ↦ gradient (fun u ↦ F (u, Prod.snd z)) (Prod.fst z))

/-- Proposition 6.8 (prop:return, eq:return-rows and eq:return-regular-set).
Apply the two matrix fields to the band gradient and divide by the
strictly positive label derivative. Both operations preserve joint
regularity and definability on the precise open cylinder. -/
theorem row (i : Fin ℓ) (hO : O ⊆ D.C.polarDomain) (ho : IsOpen O)
    (hR : ContDiffOn ℝ 1 R O) (hdR : D.C.S.DefMatrix O R)
    (hc : ContDiffOn ℝ 2 F J₀) (hd : Cap.DefGraph D.C.S J₀ (singletonCoord ∘ F))
    (hp : ∀ y ∈ O, ∀ s ∈ Ioo 0 ρ, 0 < deriv (fun t ↦ F (y, t)) s) :
    let φ := fun z : Point ℓ × ℝ ↦ workRow D.L.a D.L.gbar R F i z.1 z.2
    ContDiffOn ℝ 1 φ J₀ ∧ Cap.DefGraph D.C.S J₀ (singletonCoord ∘ φ) := by
  intro φ
  obtain ⟨hδ, hdδ, hα, hdα⟩ := partials D ho hc hd
  have hm : MapsTo Prod.fst J₀ O := fun _ h ↦ h.1
  have hs := hm.mono_right hO
  constructor
  · have hg := (Comparison.metric_smooth D.C D.L).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have hi := (contDiffOn_infty.mp (inverse_matrix_smooth ℓ) 1).comp hg
      (fun y hy ↦ ((Comparison.metric_bounds D.C D.L).1 y hy).2)
    have hG := (chartAction.contDiff.comp_contDiffOn (hi.comp contDiffOn_fst hs)).clm_apply hα
    have hM := (chartAction.contDiff.comp_contDiffOn (hR.comp contDiffOn_fst hm)).clm_apply hG
    have ha := ((Comparison.radius_data D.C D.L).1.of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp contDiffOn_fst hs
    let π : Point ℓ →L[ℝ] ℝ := EuclideanSpace.proj i
    exact (ha.mul (π.contDiff.comp_contDiffOn hM)).div hδ
      (fun z hz ↦ (hp z.1 hz.1 z.2 hz.2).ne')
  · have hn : 0 < ℓ := Nat.succ_pos _
    have hk : 0 < ℓ + 1 := Nat.succ_pos _
    let Q := Cap.pair '' J₀
    have hx : D.C.S.DefMap Q (fstCoord ℓ 1) := by
      have hu : Tuple (fun x ↦ fstCoord ℓ 1 (fstCoord (ℓ + 1) ℓ x)) :=
        fun j ↦ first _ _ (j.castAdd 1)
      apply map_of_test
      exact ((first _ _).mem (Nat.add_pos_left hk ℓ) hk (D.C.S.domain (graph_iff.mp hd))).conj
        ((second _ _).eq hu D.C.S)
    have hy : MapsTo (fstCoord ℓ 1) Q O := by
      rintro _ ⟨z, hz, rfl⟩
      rw [Cap.pair, fstCoord_concat]
      exact hz.1
    have hg : FrameCalc.MDef D.C.S D.C.polarDomain D.L.gbar := Comparison.metric_def D.C D.L
    have hi := hg.inv hn hn (fun y hy ↦
      ((Comparison.metric_bounds D.C D.L).1 _ hy).2.det_pos.ne')
    have hG : FrameCalc.MDef D.C.S Q (fun x ↦ (D.L.gbar (fstCoord ℓ 1 x))⁻¹) :=
      RankAux.compose_def hn hx hi (hy.mono_right hO)
    have hM : FrameCalc.MDef D.C.S Q (R ∘ fstCoord ℓ 1) :=
      RankAux.compose_def hn hx hdR hy
    have ha : D.C.S.DefScalar Q (D.L.a ∘ fstCoord ℓ 1) :=
      RankAux.compose_def hn hx (Comparison.radius_data D.C D.L).2.2.1 (hy.mono_right hO)
    have hφ := RankAux.coord_def hk hn
      (action_def hk hn hn hM (action_def hk hn hn hG (graph_iff.mp hdα))) i
    have hden : D.C.S.DefScalar Q (δ₀ ∘ readPair) := graph_iff.mp hdδ
    apply graph_iff.mpr
    change D.C.S.DefScalar Q (φ ∘ readPair)
    apply Barrier.NoReturn.combine (Barrier.NoReturn.mul_def ha hφ) hden
      (fun a b t ↦ t * b = a) (fun a b t ↦ (t.mul b).eq a D.C.S)
    rintro _ ⟨z, hz, rfl⟩ t
    simp only [Function.comp_apply, read_pair]
    rw [Cap.pair, fstCoord_concat]
    exact (eq_div_iff (hp z.1 hz.1 z.2 hz.2).ne').symm

#print axioms row

end DefinableGradient.Polar.Exclusion.Regular
