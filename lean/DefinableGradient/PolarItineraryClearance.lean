module

public import DefinableGradient.PolarItineraryError

/-! # Clearance over the shifted reference on the refined filter -/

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

/-- Theorem 4.8 (nri:polar). The reference retains the complete
type on 𝒢. The relative error, ρ → 0 and the wall-distance bound
give absolute convergence and clearance there. -/
theorem cleared (ht : IsTimeFilter C.J G) (hi : C.exterior ⊆ G)
    (hc : CompleteOpenType C.S C.J C.exterior C.J φ)
    (hw : ∀ A : Set (Point (C.m + 1)), IsWall C.S A →
      ∃ D ∈ C.exterior, D ⊆ good C E ∧ ∀ t ∈ D, C.ρ t / 2 ≤ Metric.infDist (φ t) A)
    {w : Point C.k}
    (hr : HasLimit G (good C E) (fun t ↦ (C.ρ t)⁻¹ * error C φ w t) 0) :
    CompleteOpenType C.S C.J G C.J φ ∧ HasLimit G C.J (error C φ w) 0 ∧
      Clearance C.S G C.J φ (error C φ w) := by
  have hsmall (δ : ℝ) (hδ : 0 < δ) :
      {t ∈ good C E | error C φ w t < δ * C.ρ t} ∈ G := by
    refine ht.upward (hr δ hδ) ?_ (fun _ h ↦ C.time.domain C.visits.1 h.1.1.1.1)
    intro t h
    have hp : 0 < C.ρ t := h.1.1.1.2
    refine ⟨h.1,?_⟩
    have hh := h.2
    dsimp only at hh
    rw [sub_zero,Real.norm_eq_abs] at hh
    rw [mul_comm δ]
    exact (inv_mul_lt_iff₀ hp).mp (abs_lt.mp hh).2
  refine ⟨fun A ha ↦ ⟨(hc _ ha).1.imp (fun h ↦ hi h) (fun h ↦ hi h),
    fun h ↦ hi ((hc A ha).2 h)⟩,?_,?_⟩
  · intro ε hε
    have hb := ht.inter (hsmall 1 one_pos) (hi (C.inclusion (C.vanishing ε hε)))
    refine ht.upward hb ?_ (sep_subset _ _)
    intro t h
    have he := h.1.2
    have hx := h.2.2
    rw [sub_zero] at hx
    rw [one_mul,(C.radii.2.2 t h.2.1).2] at he
    refine ⟨ht.domain hb h,?_⟩
    rw [sub_zero,Real.norm_of_nonneg (show 0 ≤ error C φ w t from norm_nonneg _)]
    exact he.trans ((chart_second_bound _ _).trans_lt hx)
  intro A ha ε hε
  obtain ⟨D,hD,_,hd⟩ := hw A ha
  have hb := ht.inter (hi hD) (hsmall _ (half_pos hε))
  refine ht.upward hb ?_ (sep_subset _ _)
  intro t h
  refine ⟨ht.domain hb h,h.2.2.trans_le ?_⟩
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hd _ h.1) hε.le

#print axioms cleared

end DefinableGradient.Polar.Height
