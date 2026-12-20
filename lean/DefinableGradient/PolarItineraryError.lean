module

public import DefinableGradient.PolarItineraryInverse

/-! # Vanishing of the discrepancy relative to the radius -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Height
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open FrameRows ExteriorOrder

variable (C : Excursions.Data) {t : ℝ} {y : Point C.m}

open FrameCalc FrameSmooth
variable {Ξ : Mat C.k} {S : Matrix (Fin C.k) (Fin C.m) ℝ}

variable {E : Set (Point (C.m + 1))} {τ : ℝ}

variable {φ : ℝ → Point (C.m + 1)}

variable {p : ℕ+} {l : Point (C.m + 1) → Point p}

variable {𝓐 𝓒 : Set (Set (Point (dim C.m C.k)))}
  {f : Point (dim C.m C.k) → Point p}

variable {v : Point C.k}

variable {G : Set (Set ℝ)}

/-- Theorem 4.8 (nri:polar). The discrepancy ξ in the physical space. -/
def error (φ : ℝ → Point (C.m + 1)) (w : Point C.k) (t : ℝ) :=
  ‖C.x t - gamma C w (φ t)‖

/-- Theorem 4.8 (nri:polar). The discrepancy is exactly ρ times
the norm of the difference of normalized heights. -/
theorem error_eq
    (hφ : ∀ t ∈ good C E, φ t = concatenate (base C t) (singletonCoord (C.ρ t)))
    (w : Point C.k) (ht : t ∈ good C E) :
    error C φ w t = C.ρ t * ‖normalized C t - w‖ := by
  have hr : 0 < C.ρ t := ht.1.1.2
  have he : C.ρ t • normalized C t = height C t - C.h (base C t) :=
    smul_inv_smul₀ hr.ne' _
  have hq : φ t (Fin.last C.m) = C.ρ t := by
    rw [hφ t ht]
    exact Fin.append_right _ _ (0 : Fin 1)
  have hb : fstCoord C.m 1 (φ t) = base C t := by rw [hφ t ht,fstCoord_concat]
  have hx : C.x t = concatenate (base C t) (height C t) := (split_coords _).symm
  erw [error,gamma,hb,hq,hx,Fourth.cat_sub,sub_self,vertical_norm C,
    ← norm_smul_of_nonneg hr.le,smul_sub,he,sub_add_eq_sub_sub]

/-- Theorem 4.8 (nri:polar). On the refined filter the normalized
error tends to zero by eq:polar-remainder and convergence to ϖ. -/
theorem relative (hφ : ∀ t ∈ good C E, φ t = concatenate (base C t) (singletonCoord (C.ρ t)))
    (hr : ∀ τ : ℝ, 0 < τ → ∃ B ∈ C.exterior, B ⊆ good C E ∧ ∀ t ∈ B,
      ‖C.h (base C t) - C.h (C.B t) -
      toEuclideanLin (jacobian C.h (C.B t)) (base C t - C.B t)‖ ≤ 2 * τ * C.H * C.ρ t ∧
      ‖normalized C t - toEuclideanLin Ξ (C.ω t)‖ ≤ (2 * C.H + 1) * τ)
    (ht : IsTimeFilter C.J G) (hi : C.exterior ⊆ G)
    (hv : HasLimit G (good C E) C.ω v) :
    HasLimit G (good C E) (fun t ↦ (C.ρ t)⁻¹ * error C φ (toEuclideanLin Ξ v) t) 0 := by
  intro ε hε
  let K := 2 * C.H + 1 + ‖Ξ‖
  have hH := C.bounds.1
  have hk : 0 < K := by unfold K; linarith [norm_nonneg Ξ]
  let δ := ε / (2 * K)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨B,hB,hg,hb⟩ := hr δ hδ
  refine ht.upward (ht.inter (hi hB) (hv δ hδ)) ?_
    (fun _ h ↦ C.time.domain C.visits.1 h.1.1.1.1)
  rintro t ⟨h,h',hu⟩
  have hp : 0 < C.ρ t := h'.1.1.2
  refine ⟨h',?_⟩
  dsimp only
  rw [error_eq C hφ _ h',inv_mul_cancel_left₀ hp.ne',sub_zero,
    Real.norm_of_nonneg (norm_nonneg _)]
  have hle : ‖toEuclideanLin Ξ (C.ω t) - toEuclideanLin Ξ v‖ ≤ ‖Ξ‖ * δ := by
    rw [← map_sub]
    exact (show ‖toEuclideanLin Ξ (C.ω t - v)‖ ≤ ‖Ξ‖ * ‖C.ω t - v‖ from
      l2_opNorm_mulVec _ (C.ω t - v).ofLp).trans (mul_le_mul_of_nonneg_left hu.le (norm_nonneg _))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (toEuclideanLin Ξ (C.ω t)) _).trans_lt
    ((add_le_add (hb t h).2 hle).trans_lt ?_)
  rw [← add_mul]
  change K * δ < ε
  unfold δ
  field_simp
  linarith

#print axioms error
#print axioms error_eq
#print axioms relative

end DefinableGradient.Polar.Height
