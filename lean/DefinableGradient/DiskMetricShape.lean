module

public import DefinableGradient.DiskMetricRadius
public import DefinableGradient.FreezeOriginal

/-! # Applying the metric freezing estimate on the admissible subset -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:shape), the error Δ in the
original coordinates of the normal chart, used on the admissible set. -/
def delta (y : Point C.m) (z : Point C.k) :=
  let J := pairJac C.Φ (C.b (y,z)) (C.a y • z)
  Jᵀ * C.M (C.Λ (y,z)) * J - diskDiag (C.g (C.b (y,z))) (1 : Mat C.k)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:shape), apply Lemma 3.11 at
(b,az) and use the projected bound and the comparison of weights. -/
theorem shape :
    ∃ H : ℝ, 0 < H ∧ ∃ V ∈ C.family, V ⊆ C.W ∧
      ∀ y ∈ V, ∀ z ∈ C.D, (y, z) ∈ C.𝓞 → ∀ c Z,
      let b := C.b (y, z)
      let t := tangent C (y, z) c Z
      let q := normal C (y, z) c Z
      ‖toEuclideanLin (delta C y z) (concatenate t q)‖ ≤
        H * (C.a y * (‖fderiv ℝ C.N b t‖ +
          ‖y‖ ^ ((C.β : ℝ) - 1) * (‖t‖ + ‖q‖) + C.a y * ‖fderiv ℝ C.N b‖ * ‖Z‖)) := by
  obtain ⟨H,hH,h⟩ := (freezing_original C.toNormal (C.smoothM.of_le (by norm_num))
    (fun _ _ h₀ ↦ False.elim ((Nat.ne_of_gt C.positiveDim) h₀)) perp
    (by simp [perp]) (fun v hv ↦ by simp [perp,hv])).2.2
  obtain ⟨V,hV,hs,hv⟩ := shape_base C hH
  have hK := C.hK
  have hk : 0 < C.K + 1 := by linarith
  have hp : 0 < H := by linarith
  refine ⟨2 * H * (C.K+1),by positivity,V,hV,hs,?_⟩
  intro y hy z hz hx c Z b t q
  have hw : (y,z) ∈ C.W ×ˢ C.D := ⟨hs hy,hz⟩
  have ha := C.width.2.1 y (hV.1 hy)
  have h₀ := (C.lift.2.2 y (hs hy) z hz).2
  have h₁ : (b,C.a y • z) ∈ C.T := h₀ ▸ C.lift.2.1 hw
  have he : C.Λ (y,z) = C.Φ (b,C.a y • z) := by
    rw [C.physical hw,Function.comp_apply,h₀]
  have h₂ : C.Φ (b,C.a y • z) ∈ Metric.ball 0 C.ε := by
    rw [← he]
    rw [C.admissible] at hx
    exact C.flow.domain hx.2
  have hb : 0 < ‖b‖ := norm_pos_iff.mpr (fun heq ↦ C.avoidsOrigin (heq ▸
    (show b ∈ C.U from C.foot.2.1 hw)))
  obtain ⟨hP,hN,hu,hχ⟩ := hv y hy z hz
  have hf := h b (C.a y • z) ⟨h₁,h₂⟩ t q hP (add_pos_of_pos_of_nonneg hb (norm_nonneg _))
    hN (fun _ ↦ hu)
  have hz' : ‖C.a y • z‖ ≤ C.a y * (C.K+1) := by
    rw [norm_smul,Real.norm_of_nonneg ha.le]
    rw [C.disk,Metric.mem_ball,dist_zero_right] at hz
    exact mul_le_mul_of_nonneg_left hz.le ha.le
  rw [delta,he]
  have hw' := Real.rpow_nonneg (norm_nonneg y) ((C.β : ℝ) - 1)
  refine hf.trans (le_trans (b := H * (C.a y * (C.K+1)) *
    (‖fderiv ℝ C.N b t‖ + 2 * ‖y‖ ^ ((C.β : ℝ) - 1) * (‖t‖ + ‖q‖) +
      ‖fderiv ℝ C.N b‖ * (C.a y * ‖Z‖))) ?_ ?_)
  · have hq := normal_projection C (hV.1 hy) z c Z
    exact mul_le_mul (mul_le_mul_of_nonneg_left hz' hp.le)
      (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hχ (by positivity)))
        (mul_le_mul_of_nonneg_left hq (norm_nonneg _))) (by positivity) (by positivity)
  · have hpos : 0 ≤ H * (C.a y * (C.K+1)) *
        (‖fderiv ℝ C.N b t‖ + ‖fderiv ℝ C.N b‖ * (C.a y * ‖Z‖)) := by positivity
    linarith only [hpos]

#print axioms delta
#print axioms shape

end DefinableGradient.NormalChart.DiskMetric
