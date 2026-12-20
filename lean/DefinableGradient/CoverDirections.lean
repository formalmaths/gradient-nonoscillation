module

public import DefinableGradient.CoverDirectionsCompact
public import DefinableGradient.CoverDirection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Uniform quantitative transversality at two differentiable graph points -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Cover

/-- Lemma 2.37 (pre:cover). A small change of direction preserves
separation of secants, with at most a factor of two. -/
theorem Transverse.perturb {n : ℕ} {A : Set (Point n)} {v v' z : Point n} {K : ℝ}
    (h : Transverse A v K z) (hK : 0 < K) (hd : ‖v' - v‖ ≤ 1 / (2 * K)) :
    Transverse A v' (2 * K) z := by
  have hh : K * ‖v' - v‖ ≤ 1 / 2 := by
    have := (le_div_iff₀ (show 0 < 2 * K by positivity)).mp hd
    linarith
  filter_upwards [h] with w hw
  intro s
  have he : w - z - s • v = w - z - s • v' + s • (v' - v) := by
    rw [smul_sub, ← add_sub_assoc, sub_add_cancel]
  have h₁ := hw s
  rw [he] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hK.le)
  rw [norm_smul,Real.norm_eq_abs] at h₂
  linarith only [h₂,mul_le_mul_of_nonneg_right hh (abs_nonneg s)]

#print axioms Transverse.perturb

/-- Lemma 2.37 (pre:cover). The normalized conormal is small on nearby
graph secants. The normalizing denominator is nonzero because the
original form takes value one on the vertical unit vector. -/
theorem graph_conormal {m : ℕ} (D : Set (Point m)) {x : Point m}
    {f : Point m → ℝ} (hf : DifferentiableAt ℝ f x) :
    let A := (fun u ↦ concatenate u (singletonCoord (f u))) '' D
    let z := concatenate x (singletonCoord (f x))
    ∃ L : Point (m + 1) →L[ℝ] ℝ, ‖L‖ = 1 ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ w in 𝓝[A] z, ‖L (w - z)‖ ≤ ε * ‖w - z‖ := by
  intro A z
  let P := patchSplit m
  let d := fderiv ℝ f x
  let l := ((ContinuousLinearMap.snd ℝ (Point m) ℝ) -
    d.comp (ContinuousLinearMap.fst ℝ (Point m) ℝ)).comp P.toContinuousLinearMap
  have he (a : Point m) (t : ℝ) : l (concatenate a (singletonCoord t)) = t - d a := by
    change (P (P.symm (a,t))).2 - d (P (P.symm (a,t))).1 = _
    rw [P.apply_symm_apply]
  have hl : 0 < ‖l‖ := by
    apply norm_pos_iff.mpr
    intro h
    have h₁ := he 0 1
    simp [h] at h₁
  refine ⟨‖l‖⁻¹ • l,?_,?_⟩
  · rw [norm_smul_of_nonneg (inv_pos.mpr hl).le, inv_mul_cancel₀ hl.ne']
  intro ε hε
  have h₀ := hf.hasFDerivAt.isLittleO.def (mul_pos hl hε)
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp h₀
  apply Metric.mem_nhdsWithin_iff.mpr
  refine ⟨r,hr,?_⟩
  rintro _ ⟨hball,y,_,rfl⟩
  let w := concatenate y (singletonCoord (f y))
  have heq : w - z = concatenate (y - x) (singletonCoord (f y - f x)) :=
    Fourth.cat_sub _ _ _ _
  have hn : ‖y - x‖ ≤ ‖w - z‖ := by rw [heq]; exact Fourth.norm_first _ _
  have hxy : dist y x < r := by
    rw [dist_eq_norm]
    rw [Metric.mem_ball, dist_eq_norm] at hball
    exact hn.trans_lt hball
  have hrem : ‖l (w - z)‖ ≤ ‖l‖ * ε * ‖y - x‖ := by
    rw [heq,he]
    exact hb hxy
  change ‖‖l‖⁻¹ • l (w - z)‖ ≤ ε * ‖w - z‖
  rw [norm_smul_of_nonneg (inv_pos.mpr hl).le, inv_mul_le_iff₀ hl, ← mul_assoc]
  exact hrem.trans (mul_le_mul_of_nonneg_left hn (mul_pos hl hε).le)

#print axioms graph_conormal

/-- Lemma 2.37 (pre:cover). If a unit form vanishes to first order on
secants and its value on a direction is bounded away from zero, then
the secants have quantitative separation from the line in that direction. -/
theorem transverse_of_form {n : ℕ} {A : Set (Point n)} {v z : Point n}
    {L : Point n →L[ℝ] ℝ} (hL : ‖L‖ = 1)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ w in 𝓝[A] z, ‖L (w - z)‖ ≤ ε * ‖w - z‖)
    {δ : ℝ} (hd : 0 < δ) (hv : δ ≤ ‖L v‖) :
    Transverse A v (4 / δ) z := by
  let ε := min 1 ((δ / 2) / (‖v‖ + 1))
  have hp : 0 < ε := by unfold ε; positivity
  have he : ε ≤ 1 := min_le_left _ _
  have hε : ε * ‖v‖ ≤ δ / 2 := by
    have h := (le_div_iff₀ (show 0 < ‖v‖ + 1 by positivity)).mp
      (show ε ≤ (δ / 2) / (‖v‖ + 1) from min_le_right _ _)
    linarith
  filter_upwards [hsmall ε hp] with w hw
  intro s
  let u := w - z
  have h₁ : ‖L (s • v)‖ ≤ ‖u - s • v‖ + ε * ‖u‖ := by
    refine (norm_le_norm_sub_add _ (L u)).trans (add_le_add ?_ hw)
    rw [norm_sub_rev,← map_sub]
    simpa only [hL,one_mul] using L.le_opNorm (u - s • v)
  rw [map_smul,norm_smul,Real.norm_eq_abs] at h₁
  have h₂ := (mul_le_mul_of_nonneg_left hv (abs_nonneg s)).trans h₁
  have h₃ := mul_le_mul_of_nonneg_left (norm_le_norm_sub_add u (s • v)) hp.le
  rw [norm_smul,Real.norm_eq_abs] at h₃
  change |s| ≤ 4 / δ * ‖u - s • v‖
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_right he (norm_nonneg (u - s • v)),
    mul_le_mul_of_nonneg_right hε (abs_nonneg s)]

#print axioms transverse_of_form

/-- Lemma 2.37 (pre:cover), selection of directions for two graph faces.
The finite family and constant depend only on the prescribed open region.
The two functions need only be differentiable at the selected point. -/
theorem directions {m : ℕ} {Ω : Set (Point (m + 1))} (ho : IsOpen Ω) (hn : Ω.Nonempty) :
    ∃ (P : Set (Point (m + 1))) (K : ℝ), P.Finite ∧ P ⊆ Ω ∧ 0 < K ∧
      ∀ (D : Set (Point m)) (x : Point m), x ∈ D → IsOpen D → ∀ f g : Point m → ℝ,
        DifferentiableAt ℝ f x → DifferentiableAt ℝ g x → ∃ v ∈ P,
          Transverse ((fun u ↦ concatenate u (singletonCoord (f u))) '' D) v K
            (concatenate x (singletonCoord (f x))) ∧
          Transverse ((fun u ↦ concatenate u (singletonCoord (g u))) '' D) v K
            (concatenate x (singletonCoord (g x))) := by
  obtain ⟨P,δ,hP,hsub,hd,hpair⟩ := directions_compact ho hn
  refine ⟨P,4 / δ,hP,hsub,by positivity,?_⟩
  intro D x _ _ f g hf hg
  obtain ⟨L,hL,hl⟩ := graph_conormal D hf
  obtain ⟨M,hM,hm⟩ := graph_conormal D hg
  obtain ⟨v,hv,hvL,hvM⟩ := hpair L M hL hM
  exact ⟨v,hv,transverse_of_form hL hl hd hvL,transverse_of_form hM hm hd hvM⟩

#print axioms directions

end DefinableGradient.Cover
