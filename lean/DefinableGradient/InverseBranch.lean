module

public import DefinableGradient.InversePoint
public import DefinableGradient.InverseVariation
import Mathlib.Tactic.Linarith

/-! # The unique local solution at each point of the prescribed tube -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.NormalChart
open Formula Minimum OMinimal

variable {𝓢 : OMinimal} {m : ℕ} {p k : ℕ+} {H : ℝ}
  {δ : Point m → ℝ} {U : Set (Point m)} {h : Point m → Point k}
  {N : Point m → Matrix (Fin (m + k.val)) (Fin k) ℝ}
  {P : Point m → Point (m + k.val)} {S : Point m → Mat (m + k.val)}
  {Φ : Point m × Point k → Point (m + k.val)}
  {V : Set (Point (m + k.val))} {Y : Point (m + k.val) → Point m × Point k}


theorem vertical_norm (w : Point k) :
    ‖concatenate (0 : Point m) w‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Fourth.norm_cat, norm_zero]
  ring

/-- Lemma 2.45 (nri:s2:inverse), passing from eq:chart:variation to the
Newton argument. All differentiability bounds hold on the closed ball. -/
theorem ChartBounds.ball_domain (hb : ChartBounds 𝓢 m p k H δ U h N P S Φ)
    (hδ : ∀ u v, |δ u - δ v| ≤ ‖u - v‖) (hU : U = {u | 0 < δ u})
    (u : Point m) (hu : u ∈ U) (q : Point (m + k.val))
    (hq : ‖q - concatenate u (0 : Point k)‖ ≤ (8 * H ^ 2)⁻¹ * δ u) :
    (unpack m k.val q).1 ∈ U ∧ DifferentiableAt ℝ (Φ ∘ unpack m k.val) q := by
  have hd : (unpack m k.val q).1 ∈ Metric.closedBall u ((8 * H ^ 2)⁻¹ * δ u) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    apply (Fourth.norm_first _ (unpack m k.val q).2).trans
    have ht := Fourth.cat_sub (unpack m k.val q).1 u (unpack m k.val q).2 (0 : Point k)
    rw [cat_unpack, sub_zero] at ht
    rwa [← ht]
  have hh := (hb.variation_base hδ hU u hu _ hd).1
  have hp : (p.val : WithTop ℕ∞) ≠ 0 := by exact_mod_cast p.pos.ne'
  have hreg := hb.regular_chart.contDiffAt
    (((open_U hδ hU).prod isOpen_univ).mem_nhds
      (show unpack m k.val q ∈ U ×ˢ univ from ⟨hh,mem_univ _⟩))
  exact ⟨hh,(hreg.differentiableAt hp).comp q (unpack m k.val).differentiableAt⟩

/-- Lemma 2.45 (nri:s2:inverse), eq:chart:branch with the two error bounds. -/
theorem ChartBounds.branch_at (hb : ChartBounds 𝓢 m p k H δ U h N P S Φ)
    (hδ : ∀ u v, |δ u - δ v| ≤ ‖u - v‖) (hU : U = {u | 0 < δ u})
    (a τ : ℝ) (ha : a = (8 * H ^ 2)⁻¹) (ht : τ = (4 * H)⁻¹ * a)
    (hV : V = joint '' {p : Point m × Point k | p.1 ∈ U ∧ ‖p.2 - h p.1‖ < τ * δ p.1})
    (z : Point (m + k.val)) (hz : z ∈ V) :
    let u := fstCoord m k.val z
    ∃ y : Point m × Point k, (∀ q : Point m × Point k,
      y = q ↔ q.1 ∈ U ∧ ‖joint q - concatenate u (0 : Point k)‖ < a * δ u ∧ Φ q = z) ∧
      Function.Injective (fderiv ℝ (Φ ∘ unpack m k.val) (joint y)) ∧
      ‖joint y - concatenate u (0 : Point k)‖ ≤ 2 * H * ‖z - P u‖ ∧
      ‖joint y - concatenate u (0 : Point k) - Matrix.toEuclideanLin (S u)⁻¹ (z - P u)‖ ≤
        16 * H ^ 4 * (δ u)⁻¹ * ‖z - P u‖ ^ 2 := by
  subst τ a
  rw [hV] at hz
  obtain ⟨⟨u,w⟩,⟨hu,hw⟩,rfl⟩ := hz
  simp only [joint, fstCoord_concat] at *
  let c := concatenate u (0 : Point k)
  let f := Φ ∘ unpack m k.val
  have hc : f c = P u := by
    simp only [f,c, Function.comp_apply, unpack_cat, hb.chart u hu, map_zero, add_zero]
  have hdu : 0 < δ u := hU.subset hu
  have hi : ‖(S u)⁻¹‖ ≤ H := by
    apply le_trans _ (hb.estimate u hu)
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
  have hs : ‖concatenate u w - f c‖ < (4 * H)⁻¹ * (8 * H ^ 2)⁻¹ * δ u := by
    rw [hc, hb.graph u hu, Fourth.cat_sub, sub_self, vertical_norm]
    exact hw
  obtain ⟨x,hx,he,huniq,hin,hlin,hquad⟩ := inverse_point (hb.nonsingular u hu) hi hb.bound hdu hs
    (fun q hq ↦ ⟨(hb.ball_domain hδ hU u hu q hq).2, hb.variation hδ hU u hu q hq⟩)
  rw [hc] at hlin hquad
  refine ⟨unpack m k.val x, ?_, by rw [cat_unpack]; exact hin,
    by rw [cat_unpack]; exact hlin, by rw [cat_unpack]; exact hquad⟩
  intro q
  constructor
  · rintro rfl
    exact ⟨(hb.ball_domain hδ hU u hu x hx.le).1, by rw [cat_unpack]; exact hx, he⟩
  · rintro ⟨_,hq,hq'⟩
    have hy : f (joint q) = concatenate u w := by
      rw [show f (joint q) = Φ q by simp [f, joint]]
      exact hq'
    rw [← huniq (joint q) hq hy, joint, unpack_cat]

#print axioms vertical_norm
#print axioms ChartBounds.ball_domain
#print axioms ChartBounds.branch_at
end DefinableGradient.NormalChart
