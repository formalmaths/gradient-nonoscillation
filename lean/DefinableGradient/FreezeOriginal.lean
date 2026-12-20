module

public import DefinableGradient.FreezeShape

/-! # Freezing the metric on the graph -/

@[expose] public section
noncomputable section
open Set
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.NormalChart
open Freezing

/-- Lemma 3.11 (nri:freezing). All three conclusions of the metric estimate. -/
theorem freezing_original : FreezingStatement := by
  intro C hc h₀ π₀ _ hπ
  dsimp only
  refine ⟨fun _ hu ↦ zero_section C hu,fun _ hu hp ↦ derivative C hc hu hp,?_⟩
  obtain ⟨A,ha,hb⟩ := frame_bound C
  have ha' : 0 < A := by linarith
  have hl := C.flow.hL
  have hf := zero_lt_one.trans_le (factor_one C)
  have hk : 0 ≤ kappa C A := by unfold kappa; positivity
  let H := 10 * A ^ 2 * (1 + kappa C A)
  have hh : 2 * A ≤ H := by
    unfold H
    nlinarith only [ha,show 0 ≤ A ^ 2 * kappa C A by positivity,sq_nonneg (A - 2)]
  refine ⟨H,by linarith,?_⟩
  intro u v h b q hp hpos hs hsep
  have hu : u ∈ C.U := (C.tube.1 h.1).1
  have ha₁ := hb u hu hp
  have ha₂ := norm_nonneg (fderiv ℝ C.P u)
  have ha₃ := norm_nonneg (C.M (C.P u))
  have ha₄ := norm_nonneg ((C.M (C.P u))⁻¹)
  have ha₅ := norm_nonneg (C.N u)
  have hd : ‖fderiv ℝ C.P u‖ ≤ A := by linarith
  have hn : ‖C.N u‖ ≤ A := by linarith
  have hm : ‖C.M (C.P u)‖ ≤ A := by linarith
  have hz := chart_bound C h.1 ha (by linarith) hs
  obtain ⟨he,ht⟩ := combined C hc h₀ h hpos ha hn hd
    (fun hdim ↦ (mul_le_mul_of_nonneg_right hh (norm_nonneg v)).trans (hsep hdim))
  exact shape C hc h.1 ha (le_refl H) hd hn hm ht hz he (π₀ v) (hπ v) b q

#print axioms freezing_original

end DefinableGradient.NormalChart
