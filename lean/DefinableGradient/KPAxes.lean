module

public import DefinableGradient.CoverRank
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-! # Uniform choices of coordinate projections on tangent planes -/

@[expose] public section
noncomputable section
open Set Filter Topology Module
namespace DefinableGradient.KP

variable {d n : ℕ}

/-- Lemma 2.37 (pre:cover), external decomposition. A full-rank coordinate minor
keeps a lower bound throughout a neighborhood of an injective linear map. -/
theorem axes_near (L : Point d →L[ℝ] Point n) (hi : Function.Injective L) :
    ∃ C : ℝ, ∀ᶠ M in 𝓝 L, ∃ i : Fin d ↪ Fin n,
      ∀ x : Point d, ‖x‖ ≤ C * ‖Cover.select i (M x)‖ := by
  obtain ⟨i,hi'⟩ := Cover.coordinate_minor L hi
  let P := fun M : Point d →L[ℝ] Point n ↦ (Cover.select i).comp M
  obtain ⟨K,_,hK⟩ := (P L).toLinearMap.injective_iff_antilipschitz.mp hi'.1
  have hc : Continuous P := continuous_const.clm_comp continuous_id
  have hn : ∀ᶠ M in 𝓝 L, (K : ℝ) * ‖P L - P M‖ < 1 / 2 := by
    apply ((continuous_const.mul (continuous_const.sub hc).norm).tendsto L).eventually
      (gt_mem_nhds _)
    simp [P]
  refine ⟨2 * (K : ℝ), ?_⟩
  filter_upwards [hn] with M hM
  refine ⟨i, ?_⟩
  intro x
  have h₁ : ‖x‖ ≤ (K : ℝ) * ‖P L x‖ := ZeroHomClass.bound_of_antilipschitz _ hK x
  have h₂ : ‖P L x‖ ≤ ‖P L - P M‖ * ‖x‖ + ‖P M x‖ :=
    (norm_le_norm_sub_add _ _).trans (add_le_add_left ((P L - P M).le_opNorm x) _)
  change ‖x‖ ≤ 2 * (K : ℝ) * ‖P M x‖
  linarith only [h₁.trans (mul_le_mul_of_nonneg_left h₂ K.coe_nonneg),
    mul_le_mul_of_nonneg_right hM.le (norm_nonneg x)]

#print axioms axes_near

/-- Lemma 2.37 (pre:cover), external decomposition. Compactness of the
isometric embeddings gives a single estimate for their coordinate minors. -/
theorem axes_isometries (d n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : Point d →L[ℝ] Point n, (∀ x, ‖L x‖ = ‖x‖) →
      ∃ i : Fin d ↪ Fin n, ∀ x : Point d, ‖x‖ ≤ C * ‖Cover.select i (L x)‖ := by
  let A := {L : Point d →L[ℝ] Point n | ∀ x, ‖L x‖ = ‖x‖}
  have hA : IsCompact A := by
    apply (isCompact_closedBall (0 : Point d →L[ℝ] Point n) 1).of_isClosed_subset
    · rw [show A = ⋂ x : Point d, {L : Point d →L[ℝ] Point n | ‖L x‖ = ‖x‖} from
        Set.ofPred_forall _]
      exact isClosed_iInter fun _ ↦
        isClosed_eq (continuous_id.clm_apply continuous_const).norm continuous_const
    · intro L hL
      rw [Metric.mem_closedBall, dist_zero_right]
      exact L.opNorm_le_bound zero_le_one fun x ↦ by rw [hL x, one_mul]
  let U := fun C : ℝ ↦ interior {L : Point d →L[ℝ] Point n |
    ∃ i : Fin d ↪ Fin n, ∀ x : Point d, ‖x‖ ≤ C * ‖Cover.select i (L x)‖}
  have hu : A ⊆ ⋃ C, U C := by
    intro L hL
    have hi : Function.Injective L := by
      intro x y hxy
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      rw [← hL, map_sub, hxy, sub_self, norm_zero]
    obtain ⟨C,hC⟩ := axes_near L hi
    exact mem_iUnion.mpr ⟨C,mem_interior_iff_mem_nhds.mpr hC⟩
  obtain ⟨T,hT⟩ := hA.elim_finite_subcover U (fun _ ↦ isOpen_interior) hu
  obtain ⟨B,hB⟩ := T.finite_toSet.bddAbove
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro L hL
  obtain ⟨C,hC,h⟩ := mem_iUnion₂.mp (hT (show L ∈ A from hL))
  obtain ⟨i,hi⟩ := interior_subset h
  exact ⟨i,fun x ↦ (hi x).trans (mul_le_mul_of_nonneg_right
    ((hB hC).trans (le_max_right _ _)) (norm_nonneg _))⟩

#print axioms axes_isometries

/-- Lemma 2.37 (pre:cover), external decomposition. Apply the estimate
to an orthonormal parametrization of the image of the differential. -/
theorem axes_bound {d n : ℕ} (_hdn : d ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : Point d →L[ℝ] Point n, Function.Injective L →
      ∃ i : Fin d ↪ Fin n, ∀ x : Point d, ‖L x‖ ≤ C * ‖Cover.select i (L x)‖ := by
  obtain ⟨C,hC,h⟩ := axes_isometries d n
  refine ⟨C,hC,?_⟩
  intro L hi
  let E := L.toLinearMap.range
  have hd : finrank ℝ E = d := (LinearMap.finrank_range_of_inj (f := L.toLinearMap)
    hi).trans finrank_euclideanSpace_fin
  let b := (stdOrthonormalBasis ℝ E).reindex (finCongr hd)
  let M := E.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  obtain ⟨i,hi'⟩ := h M.toContinuousLinearMap M.norm_map
  refine ⟨i,?_⟩
  intro x
  let y : E := ⟨L x, x, rfl⟩
  have hr := hi' (b.repr y)
  change ‖b.repr y‖ ≤ C * ‖Cover.select i (b.repr.symm (b.repr y) : E)‖ at hr
  rw [b.repr.symm_apply_apply, b.repr.norm_map] at hr
  exact hr

#check @axes_bound
#print axioms axes_bound

end DefinableGradient.KP
