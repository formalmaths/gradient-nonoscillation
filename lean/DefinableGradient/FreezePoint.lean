module

public import DefinableGradient.FreezeAnnulus

/-! # Dyadic decay when the graph base is a point -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Freezing
open Matrix Barrier.NoReturn

variable (C : Normal) {u : Point C.m} {v : Point C.k} {A : ℝ}

/-- Lemma 3.11 (nri:freezing), the dyadic factor in the point-base bound. -/
def factor := (1 - (2 : ℝ) ^ (-(C.β : ℝ)))⁻¹

/-- Lemma 3.11 (nri:freezing), enlargement from the two bounds to κ. -/
theorem factor_one : 1 ≤ factor C := by
  have hb : 0 < (C.β : ℝ) := by exact_mod_cast C.flow.hβ.1
  have hh := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
    (neg_lt_zero.mpr hb)
  exact (one_le_inv₀ (sub_pos.mpr hh)).mpr (sub_le_self _ (by positivity))

/-- Lemma 3.11 (nri:freezing), the two assertions for m = 0 by Lemma 2.5(ii). -/
theorem point_base (h₀ : ∀ x ∈ C.U, C.m = 0 → C.P x = 0) (hm : C.m = 0)
    (h : (u, v) ∈ C.T ∩ C.Φ ⁻¹' Metric.ball 0 C.ε) (hpos : 0 < ‖u‖ + ‖v‖)
    (ha : 2 ≤ A) (hn : ‖C.N u‖ ≤ A) :
    ‖C.M (C.Φ (u, v)) - C.M (C.P u)‖ ≤ C.L * A * factor C * weight C u v * ‖v‖ ∧
    fderiv ℝ (C.M ∘ C.P) u = 0 := by
  have hz (b : Point C.m) : b = 0 := by
    ext i
    have := i.isLt
    omega
  have hp := h₀ u (C.tube.1 h.1).1 hm
  have hv : 0 < ‖v‖ := by simpa only [hz u,norm_zero,zero_add] using hpos
  have hw : ‖v‖ ^ (C.β : ℝ) = weight C u v * ‖v‖ := by
    have he : ‖concatenate u (singletonCoord ‖v‖)‖ = ‖v‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),radius_sq,hz u,norm_zero]
      ring
    rw [weight,he,Real.rpow_sub_one hv.ne',div_mul_cancel₀ _ hv.ne']
  have ha' : 1 ≤ A := by linarith
  have he : ‖C.Φ (u, v)‖ ≤ A * ‖v‖ := by
    rw [C.expression _ h.1,hp,zero_add]
    exact (chart_action_bound _ _).trans (by gcongr)
  have hb : 0 < (C.β : ℝ) := by exact_mod_cast C.flow.hβ.1
  have hb' : (C.β : ℝ) ≤ 1 := by exact_mod_cast C.flow.hβ.2
  have he' : ‖C.Φ (u, v)‖ ^ (C.β : ℝ) ≤ A * ‖v‖ ^ (C.β : ℝ) := by
    refine (Real.rpow_le_rpow (norm_nonneg _) he hb.le).trans ?_
    rw [Real.mul_rpow (by linarith) (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le ha' hb')
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hL := C.flow.hL
  have hf := zero_lt_one.trans_le (factor_one C)
  let M : C(↥(Metric.ball (0 : Point (dim C.m C.k)) C.ε), Mat (dim C.m C.k)) :=
    ⟨fun x ↦ C.M x.val, continuousOn_iff_continuous_domRestrict.mp C.flow.continuousM⟩
  have hd := annular_decay hL C.flow.hε.1 M C.flow.hβ.1 C.flow.annular ⟨_, h.2⟩
  change ‖C.M (C.Φ (u, v)) - C.M 0‖ ≤
    (2 * (1 - (2 : ℝ) ^ (-(C.β : ℝ))))⁻¹ * C.L * ‖C.Φ (u, v) - 0‖ ^ (C.β : ℝ) at hd
  rw [sub_zero,mul_inv] at hd
  constructor
  · rw [hp,mul_assoc _ (weight C u v),← hw]
    refine hd.trans ?_
    calc
      _ ≤ (1 * factor C) * C.L * (A * ‖v‖ ^ (C.β : ℝ)) := by
        change (2 : ℝ)⁻¹ * factor C * C.L * _ ≤ _
        gcongr
        norm_num
      _ = _ := by ring
  · ext1 b
    rw [hz b,map_zero,map_zero]

#print axioms factor_one
#print axioms point_base

end DefinableGradient.NormalChart.Freezing
