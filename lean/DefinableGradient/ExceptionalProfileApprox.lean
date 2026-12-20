module

public import DefinableGradient.ExceptionalProfileEstimate

/-! # The two profiles and their common limiting matrix -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ExceptionalProfile
open Matrix OMinimal Formula Minimum Time FrameRows

variable (C : Width) {O : Set (Point C.m)} {K H : ℝ} {A : Mat C.k}
  {R : Matrix (Fin C.k) (Fin C.m) ℝ}
  {b : ℝ → Point C.m} {ζ v : ℝ → Point C.k}
open Visits

/-- Lemma 3.35 (nri:r3:good), the time set ℒ of bounded profiles. -/
def disk (K : ℝ) := C.𝓙 ∩ profile C ⁻¹' Metric.closedBall 0 K

/-- Lemma 3.35 (nri:r3:good, eq:s3-vertical), the set 𝔘. -/
def good (b : ℝ → Point C.m) := {t ∈ C.𝓙 | b t ∈ C.U ∧ C.a (b t) ≤ 1}

set_option maxHeartbeats 600000 in
-- Combine the chart, operator estimates and the exact scale choice.
/-- Lemma 3.35(ii) (nri:r3:good, eq:s3-vertical). The strengthened
approximation used again in the refined filter. -/
theorem approximation (hK : 1 ≤ K) (hH : 1 ≤ H) (hO : O ∈ C.family)
    (h : ∀ y ∈ O,
      K * ‖C.N y‖ + ‖jacobian C.h y‖ + ‖vertical C y‖ + ‖(vertical C y)⁻¹‖ ≤ H)
    (hl : ∀ δ : ℝ, 0 < δ → ∃ D ∈ C.family, D ⊆ O ∧ ∀ y ∈ D,
      ‖vertical C y - A‖ + ‖jacobian C.h y - R‖ < δ)
    (hx : ∀ t ∈ C.J, concatenate (b t) (ζ t) = C.x t)
    (hv : ∀ t ∈ C.J ∩ b ⁻¹' C.U, C.a (b t) • v t = ζ t - C.h (b t)) :
    ∀ ε : ℝ, 0 < ε → ∃ D ∈ C.𝓓, D ∩ disk C K ⊆ good C b ∧
      ∀ t ∈ D ∩ disk C K, b t ∈ Metric.closedBall (C.B t) (H * C.a (C.B t)) ∧
        C.a (b t) ≤ 2 * C.a (C.B t) ∧ ‖v t - toEuclideanLin A (profile C t)‖ < ε := by
  intro ε hε
  have hk := zero_lt_one.trans_le hK
  have hh := zero_lt_one.trans_le hH
  let r := 2 * H + K + K * ‖A‖
  have hr : 0 < r := by unfold r; positivity
  let τ := min (1/4) (ε * (4 * r)⁻¹)
  have ht : 0 < τ := by unfold τ; positivity
  have ht' : τ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hε' : 2 * τ * r ≤ ε / 2 := by
    have h₁ : τ ≤ ε / (4 * r) := by rw [div_eq_mul_inv]; exact min_le_right _ _
    linarith [(le_div_iff₀ (by positivity : 0 < 4 * r)).mp h₁]
  obtain ⟨D,hD,hs,hd⟩ := flat C hH hl ht
  let V := D ∩ {t ∈ C.𝓙 | ‖(C.a ∘ C.B) t - 0‖ < 1/2}
  have hV : V ∈ C.𝓓 := C.time.inter hD (C.small _ (by norm_num))
  suffices he : ∀ t ∈ V ∩ disk C K, t ∈ good C b ∧
      b t ∈ Metric.closedBall (C.B t) (H * C.a (C.B t)) ∧
      C.a (b t) ≤ 2 * C.a (C.B t) ∧ ‖v t - toEuclideanLin A (profile C t)‖ < ε from
    ⟨V,hV,fun t hmem ↦ (he t hmem).1,fun t hmem ↦ (he t hmem).2⟩
  intro t htV
  have htD := htV.1.1
  have hb := hs htD
  have ha := C.width.2.1 _ (hO.1 hb.2)
  have hu : ‖profile C t‖ ≤ K := by
    simpa only [mem_preimage,Metric.mem_closedBall,dist_zero_right] using htV.2.2
  obtain ⟨hz,hζ⟩ := horizontal C hO h hx hb.1 hb.2 hu
  have hf := hd t htD
  have hw := hf _ hz
  have hcen := hf _ (Metric.mem_closedBall_self (mul_nonneg hh.le ha.le))
  have hv' := hv t ⟨C.time.domain hD htD,hO.1 hw.1⟩
  have hrem := remainder C hH hO ht hb.2 hf hz
  rw [show C.h (b t) - C.h (C.B t) -
        toEuclideanLin (jacobian C.h (C.B t)) (b t - C.B t) =
        C.a (C.B t) • toEuclideanLin (vertical C (C.B t)) (profile C t) -
          C.a (b t) • v t by
        rw [hv',eq_sub_of_add_eq hζ.symm]
        abel] at hrem
  obtain ⟨hwidth,herr⟩ := estimate C ha ht ht' hw.2.2.2 hu hcen.2.2.1 hrem
  have hsml := htV.1.2.2
  rw [Function.comp_apply,sub_zero,Real.norm_of_nonneg ha.le] at hsml
  exact ⟨⟨hb.1,hO.1 hw.1,by linarith⟩,hz,hwidth,herr.trans_lt (hε'.trans_lt (half_lt_self hε))⟩

/-- Lemma 3.35(i),(ii) (nri:r3:good, eq:s3-vertical-limit, eq:s3-vertical).
Choose a single invertible matrix and a single uniform radius constant. -/
theorem profiles (hK : 1 ≤ K)
    (hx : ∀ t ∈ C.J, concatenate (b t) (ζ t) = C.x t)
    (hv : ∀ t ∈ C.J ∩ b ⁻¹' C.U, C.a (b t) • v t = ζ t - C.h (b t)) :
    ∃ (A : Mat C.k) (H : ℝ), 1 ≤ H ∧ A.det ≠ 0 ∧
      HasLimit C.𝓓 C.𝓙 (fun t ↦ ‖vertical C (C.B t) - A‖) 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ D ∈ C.𝓓, D ∩ disk C K ⊆ good C b ∧
      ∀ t ∈ D ∩ disk C K, b t ∈ Metric.closedBall (C.B t) (H * C.a (C.B t)) ∧
        C.a (b t) ≤ 2 * C.a (C.B t) ∧ ‖v t - toEuclideanLin A (profile C t)‖ < ε := by
  obtain ⟨H,hH,O,hO,h⟩ := uniform C hK
  obtain ⟨A,R,hl⟩ := limits C hK hO h
  exact ⟨A,H,hH,(nonsingular C hK hH hO h hl).2,(time_limits C hl).2,
    approximation C hK hH hO h hl hx hv⟩

#print axioms disk
#print axioms good
#print axioms approximation
#print axioms profiles

end DefinableGradient.NormalChart.ExceptionalProfile
