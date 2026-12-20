module

public import DefinableGradient.UnaryScale
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-! # The coordinate segment in the differentiation-of-limits argument -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Unary

/-- Lemma 2.53 (nri:s2:diff), eq:nri:s2:radial-difference. Apply the
mean value theorem between the two scales s and 2s. -/
theorem radial_difference {f : ℝ → ℝ} {b s : ℝ} (hf : ContDiffOn ℝ 1 f (Ioo 0 b))
    (hs : s ∈ Ioo 0 (b / 2)) :
    ∃ τ ∈ Ioo s (2 * s), τ * |deriv f τ| ≤ 2 * |f (2 * s) - f s| := by
  have ht : 2 * s ∈ Ioo 0 b := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  obtain ⟨τ,hτ,h⟩ := scale_mean_value hf ht
  have he : 2 * s / 2 = s := by ring
  rw [he] at hτ h
  exact ⟨τ,hτ,by rwa [abs_mul, abs_of_pos (hs.1.trans hτ.1)] at h⟩

/-- Lemma 2.53 (nri:s2:diff), nri:s2:tangential-difference. For a fixed
coordinate segment and small positive vertical coordinate, use the mean
value theorem on its signed restriction. The unit coordinate vector can be
passed as e. -/
theorem tangential_difference {m : ℕ} {z e : Point m} {g : Point m → ℝ}
    {r σ δ : ℝ} (hr : 0 < r)
    (hd : ∀ t ∈ Icc 0 r, DifferentiableAt ℝ g (z + t • e))
    (hl : ∀ t ∈ Ioo 0 r, δ ≤ σ * fderiv ℝ g (z + t • e) e) :
    r * δ ≤ σ * (g (z + r • e) - g z) := by
  let path (t : ℝ) := z + t • e
  have hpath (t : ℝ) : HasDerivAt path e t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const e).const_add z
  have hder (t) (ht : t ∈ Icc 0 r) :
      HasDerivAt (fun a ↦ σ * g (path a)) (σ * fderiv ℝ g (path t) e) t :=
    ((hd t ht).hasFDerivAt.comp_hasDerivAt t (hpath t)).const_mul σ
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope _ _ hr
    (fun t ht ↦ (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hder t (Ioo_subset_Icc_self ht))
  have h := (hl t ht).trans_eq he
  simp only [path,zero_smul,add_zero,sub_zero] at h
  simpa [mul_sub,mul_comm r] using (le_div_iff₀ hr).mp h

/-- Lemma 2.53 (nri:s2:diff). Positive continuous
threshold and height on a coordinate segment have positive minima. The
signed difference across the segment tends to zero, contradicting its
uniform positive lower bound. -/
theorem no_exceptional_segment {m : ℕ} {z e : Point m} {r σ : ℝ}
    {g : Point m → ℝ → ℝ} {γ ε : Point m → ℝ} (hr : 0 < r)
    (hcγ : ContinuousOn (fun t : ℝ ↦ γ (z + t • e)) (Icc 0 r))
    (hcε : ContinuousOn (fun t : ℝ ↦ ε (z + t • e)) (Icc 0 r))
    (hp : ∀ t ∈ Icc 0 r, 0 < γ (z + t • e) ∧ 0 < ε (z + t • e))
    (hd : ∀ t ∈ Icc 0 r, ∀ s ∈ Ioo 0 (γ (z + t • e)),
      DifferentiableAt ℝ (fun x ↦ g x s) (z + t • e) ∧
        ε (z + t • e) ≤ σ * fderiv ℝ (fun x ↦ g x s) (z + t • e) e)
    (h₀ : Tendsto (g z) (𝓝[>] 0) (𝓝 0))
    (h₁ : Tendsto (g (z + r • e)) (𝓝[>] 0) (𝓝 0)) : False := by
  have hne := nonempty_Icc.mpr hr.le
  obtain ⟨a,ha,hγ⟩ := isCompact_Icc.exists_isMinOn hne hcγ
  obtain ⟨b,hb,hε⟩ := isCompact_Icc.exists_isMinOn hne hcε
  have hl : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      r * ε (z + b • e) ≤ σ * (g (z + r • e) s - g z s) := by
    filter_upwards [Ioo_mem_nhdsGT (hp a ha).1] with s hs
    have hh (t) (ht : t ∈ Icc 0 r) := hd t ht s ⟨hs.1,hs.2.trans_le (hγ ht)⟩
    exact tangential_difference hr (fun t ht ↦ (hh t ht).1)
      (fun t ht ↦ (hε (Ioo_subset_Icc_self ht)).trans ((hh t (Ioo_subset_Icc_self ht)).2))
  have hz : Tendsto (fun s ↦ σ * (g (z + r • e) s - g z s)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h₁.sub h₀).const_mul σ
  exact (not_le_of_gt (mul_pos hr (hp b hb).2)) (le_of_tendsto_of_tendsto tendsto_const_nhds hz hl)

#print axioms radial_difference
#print axioms tangential_difference
#print axioms no_exceptional_segment
end DefinableGradient.Unary
