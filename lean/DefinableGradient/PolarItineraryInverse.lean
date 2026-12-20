module

public import DefinableGradient.PolarItineraryGraph

/-! # Recovering the polar coordinates from the reference image -/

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

/-- Theorem 4.8 (nri:polar). The vertical difference controls the
difference of the radius parameters up to the change in h. -/
theorem gamma_difference (w : Point C.k) (z z' : Point (C.m + 1)) :
    let y := fstCoord C.m 1 z
    let y' := fstCoord C.m 1 z'
    let D := ‖gamma C w z - gamma C w z'‖
    ‖y - y'‖ ≤ D ∧ |z (Fin.last C.m) - z' (Fin.last C.m)| * ‖w‖ ≤ D + ‖C.h y - C.h y'‖ := by
  intro y y' D
  let u := C.h y + z (Fin.last C.m) • w
  let u' := C.h y' + z' (Fin.last C.m) • w
  have he : D = ‖concatenate (y - y') (u - u')‖ := congrArg norm (Fourth.cat_sub y y' u u')
  refine ⟨(Fourth.norm_first _ _).trans_eq he.symm,?_⟩
  rw [← Real.norm_eq_abs,← norm_smul,sub_smul]
  have h : z (Fin.last C.m) • w - z' (Fin.last C.m) • w = (u - u') - (C.h y - C.h y') := by
    unfold u u'
    abel
  rw [h]
  exact (norm_sub_le _ _).trans (add_le_add ((chart_second_bound _ _).trans_eq he.symm) le_rfl)

/-- Theorem 4.8 (nri:polar). Nonvanishing of Ξϖ gives injectivity
and a single inverse Lipschitz constant on the entire small domain. -/
theorem gamma_inverse {w : Point C.k} (hw : 0 < ‖w‖) :
    InjOn (gamma C w) (smallDomain C) ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ a ∈ smallDomain C, ∀ b ∈ smallDomain C, dist a b ≤ K * dist (gamma C w a) (gamma C w b) := by
  obtain ⟨L,hL⟩ := C.graph.2.2
  let K := 1 + (1 + (L : ℝ)) / ‖w‖
  have h (a) (ha : a ∈ smallDomain C) (b) (hb : b ∈ smallDomain C) :
      dist a b ≤ K * dist (gamma C w a) (gamma C w b) := by
    let x := fstCoord C.m 1 a
    let y := fstCoord C.m 1 b
    let s := a (Fin.last C.m)
    let t := b (Fin.last C.m)
    let D := ‖gamma C w a - gamma C w b‖
    obtain ⟨hx,hs⟩ := gamma_difference C w a b
    have hh := hL.dist_le_mul x ha.1.1 y hb.1.1
    rw [dist_eq_norm,dist_eq_norm] at hh
    have hst : |s - t| ≤ (1 + (L : ℝ)) / ‖w‖ * D := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hw,add_mul,one_mul]
      exact hs.trans (add_le_add le_rfl
        (hh.trans (mul_le_mul_of_nonneg_left hx (by positivity))))
    have he : ‖a - b‖ ^ 2 = ‖x - y‖ ^ 2 + |s - t| ^ 2 := by
      have h' := Fourth.norm_cat (x - y) (singletonCoord s - singletonCoord t)
      rw [← Fourth.cat_sub,show concatenate x (singletonCoord s) = a from
        (splitHomeo C.m).apply_symm_apply _,show concatenate y (singletonCoord t) = b from
        (splitHomeo C.m).apply_symm_apply _,EuclideanSpace.norm_sq_eq (singletonCoord _ - _),
        Fin.sum_univ_one,Real.norm_eq_abs] at h'
      exact h'
    rw [dist_eq_norm,dist_eq_norm]
    have hu : ‖a - b‖ ≤ ‖x - y‖ + |s - t| := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [he,add_sq]
      linarith [mul_nonneg (norm_nonneg (x - y)) (abs_nonneg (s - t))]
    exact (hu.trans (add_le_add hx hst)).trans_eq (by unfold K; rw [add_mul,one_mul])
  refine ⟨?_,K,by unfold K; positivity,h⟩
  intro a ha b hb he
  have h' := h a ha b hb
  rw [he,dist_self,mul_zero] at h'
  exact dist_le_zero.mp h'

#print axioms gamma_difference
#print axioms gamma_inverse

end DefinableGradient.Polar.Height
