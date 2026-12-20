module

public import DefinableGradient.ExteriorOriginalChart
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Lemma 7.4 (lem:exterior-decay), reflection identities and the definable metric -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace DefinableGradient.Exterior
open Formula Minimum OMinimal NormalChart

variable {n : ℕ+} {R : ℝ} {S : OMinimal} {M Q N : Point n → Mat n} {j : Point n → Point n}
    {V : Set (Point n)}

/-- Lemma 7.4 (lem:exterior-decay), eq:decay-reflection and
eq:decay-differentials. Keep the given j and Q on V. Write the
direction derivative using the tangent projection I − uuᵀ. -/
theorem chart_data (hV : S.DefSet V) (ho : IsOpen V) (hv : ∀ y ∈ V, y ≠ 0)
    (hq : ∀ y ∈ V, j y = ‖y‖ ^ (-2 : ℝ) • y ∧
      Q y = 1 - (2 * ‖y‖ ^ (-2 : ℝ)) • Matrix.vecMulVec y.ofLp y.ofLp) :
    S.DefMap V j ∧ S.DefMatrix V Q ∧ S.DefMap V direction ∧
      ContDiffOn ℝ 1 j V ∧ ContDiffOn ℝ 1 Q V ∧ ContDiffOn ℝ 1 direction V ∧
    ∀ y ∈ V, let u := direction y
      ‖j y‖ = ‖y‖⁻¹ ∧ ‖u‖ = 1 ∧ (Q y).transpose = Q y ∧
      Q y = 1 - (2 : ℝ) • Matrix.vecMulVec u.ofLp u.ofLp ∧ Q y ^ 2 = 1 ∧
      fderiv ℝ j y = ‖y‖ ^ (-2 : ℝ) •
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Q y) ∧
      fderiv ℝ direction y = ‖y‖⁻¹ •
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (1 - Matrix.vecMulVec u.ofLp u.ofLp) := by
  have hjd := inversion_def hV hv (fun y hy ↦ (hq y hy).1)
  have hQd := reflection_def hjd (fun y hy ↦ (hq y hy).1) (fun y hy ↦ (hq y hy).2)
  have hud := direction_def hV hv
  obtain ⟨hj,hQ⟩ := regularity hv hq
  have hu : ContDiffOn ℝ 1 direction V :=
    ((contDiffOn_id.norm ℝ hv).inv
      (fun x hx ↦ norm_ne_zero_iff.mpr (hv x hx))).smul contDiffOn_id
  refine ⟨hjd,hQd,hud,hj,hQ,hu,?_⟩
  intro y hy u
  have hI : j =ᶠ[𝓝 y] inversion := by
    filter_upwards [ho.mem_nhds hy] with z hz
    rw [(hq z hz).1, Real.rpow_neg (norm_nonneg _), Real.rpow_two]
    rfl
  have hnorm : ‖j y‖ = ‖y‖⁻¹ := by
    have hp := norm_pos_iff.mpr (hv y hy)
    rw [hI.eq_of_nhds, inversion, norm_smul, norm_inv, Real.norm_of_nonneg (sq_nonneg _)]
    field_simp
  have hr : Q y = 1 - (2 : ℝ) • Matrix.vecMulVec u.ofLp u.ofLp :=
    (hq y hy).2.trans (reflection_dir y)
  obtain ⟨ht,hs,_⟩ := reflection_identities (hv y hy) _ (hq y hy).2
  obtain ⟨hdj,hdu⟩ := differentials (hv y hy) _ (hq y hy).2
  refine ⟨hnorm,direction_norm (hv y hy),ht,hr,by rw [pow_two,hs],?_,?_⟩
  · rw [hI.fderiv_eq,hdj.fderiv,Real.rpow_neg (norm_nonneg _),Real.rpow_two]
  · rw [hdu.fderiv,hr,map_sub,map_one,map_smul,map_sub,map_one]
    module

#print axioms chart_data

open FrameCalc

/-- Lemma 7.4 (lem:exterior-decay). Compose
the given exterior metric with j, multiply on both sides by the
definable reflection, then add the prescribed identity at zero. -/
theorem metric_def (hR : 0 < R) (hm : S.DefMatrix {x | R < ‖x‖} M)
    (hj : MapsTo j (Metric.ball 0 R⁻¹ \ {0}) {x | R < ‖x‖})
    (hd : S.DefMap (Metric.ball 0 R⁻¹ \ {0}) j)
    (hq : S.DefMatrix (Metric.ball 0 R⁻¹ \ {0}) Q)
    (hn : N 0 = 1) (he : ∀ y ∈ Metric.ball (0 : Point n) R⁻¹ \ {0},
      N y = Q y * M (j y) * Q y) :
    S.DefMatrix (Metric.ball 0 R⁻¹) N := by
  let B := Metric.ball (0 : Point n) R⁻¹
  let V := B \ {0}
  have hM : MDef S V (M ∘ j) := RankAux.compose_def n.pos hd hm hj
  have hQ : MDef S V Q := hq
  have hm' := ((hQ.mul hM n.pos n.pos n.pos n.pos).mul hQ n.pos n.pos n.pos n.pos)
  let f := fun y ↦ concatenate y (flatten (N y))
  have hV : S.DefSet (f '' V) := by
    have h : EqOn f (fun y ↦ concatenate y (flatten (Q y * M (j y) * Q y))) V :=
      fun y hy ↦ congrArg (fun A ↦ concatenate y (flatten A)) (he y hy)
    rw [image_congr h]
    exact hm'
  have hdim := Nat.add_pos_left n.pos (n.val * n.val)
  have hzero : S.DefSet {f 0} := by
    unfold f
    rw [hn]
    exact S.defSingleton (n := ⟨_,hdim⟩) _
  have hB : B = V ∪ {0} := (sdiff_union_of_subset
    (singleton_subset_iff.mpr (Metric.mem_ball_self (inv_pos.mpr hR)))).symm
  change S.DefSet (f '' B)
  rw [hB,image_union,image_singleton,S.defSet_pos hdim]
  exact (S.boolean hdim ((S.defSet_pos hdim _).mp hV) ((S.defSet_pos hdim _).mp hzero)).2.1

#print axioms metric_def

end DefinableGradient.Exterior
