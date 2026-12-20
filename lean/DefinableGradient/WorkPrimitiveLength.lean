module

public import DefinableGradient.WorkPrimitiveMass

/-! # Extracting a long interval from the superlevel mass bound -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkPrimitive
open Matrix OMinimal Formula Minimum NormalChart

/-- Lemma 3.29 (lem:work-primitive, eq:kernel-mass). A lower mass
bound forces one component long enough to contain a closed interval of
length at least θ/(2Mr). The quarter-length margins keep both ends inside. -/
theorem long_interval {s t θ M : ℝ} {A : Set ℝ} {r : ℕ+}
    (ho : IsOpen A) (hs : A ⊆ Ioo s t) (hθ : 0 < θ) (hM : 1 ≤ M)
    (hf : (connectedComponentIn A '' A).Finite)
    (hr : (connectedComponentIn A '' A).ncard ≤ r.val)
    (hm : θ ≤ M * ∫ _v in A, (1 : ℝ)) :
    ∃ a b : ℝ, θ / (2 * M * r.val) ≤ b - a ∧ Icc a b ⊆ A := by
  have hp := zero_lt_one.trans_le hM
  have hN : (0 : ℝ) < r.val := by exact_mod_cast r.pos
  let δ := θ / (2 * M * r.val)
  have hd : 0 < δ := by unfold δ; positivity
  by_contra! h
  have hu (J) (hj : J ∈ connectedComponentIn A '' A) :
      IntegrableOn (fun _ ↦ (1 : ℝ)) J ∧ (∫ _v in J, (1 : ℝ)) ≤ 3 * δ / 2 := by
    obtain ⟨hJ,hc,he⟩ := component_interval ho hs hj
    let l := sInf J
    let u := sSup J
    have hlu : l < u := by
      apply nonempty_Ioo.mp
      change (Ioo (sInf J) (sSup J)).Nonempty
      rw [← he]
      exact hc.nonempty
    have hw : u - l ≤ 3 * δ / 2 := by
      by_contra! hw
      have hi : Icc (l + δ/4) (u - δ/4) ⊆ J := by
        rw [he]
        exact Icc_subset_Ioo (lt_add_of_pos_right _ (by positivity))
          (sub_lt_self _ (by positivity))
      exact h (l + δ/4) (u - δ/4) (show δ ≤ _ by linarith) (hi.trans hJ)
    rw [he]
    refine ⟨integrableOn_const (by simp),?_⟩
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hlu.le,
      intervalIntegral.integral_const,smul_eq_mul,mul_one]
    exact hw
  have hh := (sum_components (by positivity) ho hf hr hu).2
  have heq : M * (r.val * (3 * δ / 2)) = 3 * θ / 4 := by
    unfold δ
    field_simp
    ring
  have hg := hm.trans (mul_le_mul_of_nonneg_left hh hp.le)
  rw [heq] at hg
  linarith

#print axioms long_interval

end DefinableGradient.Levels.WorkPrimitive
