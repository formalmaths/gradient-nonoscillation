module

public import DefinableGradient.RankExact
import Mathlib.Tactic.Linarith

/-! # Passing to the visits to the normal chart -/
@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.ExactGraph
open NormalChart Time

variable {S : OMinimal} {m : ℕ} {k : ℕ+} {J : Set ℝ} {x : ℝ → Point (dim m k)}
    {𝓕 : Set (Set ℝ)} {A : Set (Point (dim m k))} (C : ExactGraph S m k J x 𝓕 A)
    {D : Set ℝ}

/-- Proposition 2.52 (nri:s2:blocks), eq:rank-chart-comparison. A late set
of zeros of the new normal in J would force a late set of zeros of w. -/
theorem chart_nonzero_global (hD : D ∈ C.𝓓) {n : ℝ → Point k}
    (he : ∀ t ∈ D, n t = 0 ↔ C.w t = 0) : {t ∈ J | n t = 0} ∉ C.𝓓 := by
  have ht := C.original.toIsTimeFilter
  intro hz
  apply C.nonzero
  exact ht.upward (ht.inter hD hz) (fun t h ↦ ⟨h.2.1, (he t h.1).mp h.2.2⟩)
    (fun _ h ↦ h.1)

/-- Proposition 2.52 (nri:s2:blocks), eq:rank-chart-comparison. The original
base and vertical error vanish, so the two new coordinates vanish jointly. -/
theorem chart_limit_global (hD : D ∈ C.𝓓) {H : ℝ} (hH : 1 ≤ H)
    {B : ℝ → Point m} {n : ℝ → Point k}
    (hc : ∀ t ∈ D, ‖concatenate (B t - C.b t) (n t)‖ ≤ 2 * H * ‖C.w t‖) :
    HasLimit C.𝓓 J (fun t ↦ concatenate (B t) (n t)) 0 := by
  have ht := C.original.toIsTimeFilter
  have hp := zero_lt_one.trans_le hH
  intro ε hε
  have hb := C.limitB (ε / 2) (half_pos hε)
  have hw := C.limitW (ε / (4 * H)) (by positivity)
  refine ht.upward (ht.inter hD (ht.inter hb hw)) ?_ (fun _ h ↦ h.1)
  rintro t ⟨hd, ⟨hj, hl⟩, _, hr⟩
  refine ⟨hj, ?_⟩
  dsimp only
  rw [sub_zero] at hl hr ⊢
  have hu := (lt_div_iff₀ (by positivity : 0 < 4 * H)).mp hr
  have hi := norm_le_norm_sub_add (concatenate (B t) (n t))
    (concatenate (C.b t) (0 : Point k))
  have he : ‖concatenate (C.b t) (0 : Point k)‖ = ‖C.b t‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Fourth.norm_cat, norm_zero,
      zero_pow (by decide : 2 ≠ 0), add_zero]
  rw [Fourth.cat_sub, sub_zero, he] at hi
  linarith only [hi, hc t hd, hl, hu]

/-- Proposition 2.52 (nri:s2:blocks), (xv)(c). Restrict the joint limit to D. -/
theorem chart_limit (hD : D ∈ C.𝓓) {H : ℝ} (hH : 1 ≤ H)
    {B : ℝ → Point m} {n : ℝ → Point k}
    (hc : ∀ t ∈ D, ‖concatenate (B t - C.b t) (n t)‖ ≤ 2 * H * ‖C.w t‖) :
    HasLimit C.𝓓 D (fun t ↦ concatenate (B t) (n t)) 0 := by
  have ht := C.original.toIsTimeFilter
  intro ε hε
  exact ht.upward (ht.inter hD (C.chart_limit_global hD hH hc ε hε))
    (fun _ h ↦ ⟨h.1, h.2.2⟩) (fun _ h ↦ ht.domain hD h.1)

/-- Proposition 2.52 (nri:s2:blocks), (xv)(a,b,d). The base type, normal
clearance, and failure of late vanishing pass to the chart visits. -/
theorem chart_restrict (hD : D ∈ C.𝓓) {B : ℝ → Point m} {n : ℝ → Point k}
    (hb : CompleteOpenType S J C.𝓓 J B)
    (hcl : Clearance S C.𝓓 J B (fun t ↦ ‖n t‖))
    (he : ∀ t ∈ D, n t = 0 ↔ C.w t = 0) :
    CompleteOpenType S J C.𝓓 D B ∧ Clearance S C.𝓓 D B (fun t ↦ ‖n t‖) ∧
      {t ∈ D | n t = 0} ∉ C.𝓓 := by
  have ht := C.original.toIsTimeFilter
  have hj := ht.domain hD
  have yes (E : Set ℝ) (h : J ∩ E ∈ C.𝓓) : D ∩ E ∈ C.𝓓 :=
    ht.upward (ht.inter hD h) (fun _ h ↦ ⟨h.1, h.2.2⟩) (inter_subset_left.trans hj)
  have no (E : Set ℝ) (h : J \ (J ∩ E) ∈ C.𝓓) : J \ (D ∩ E) ∈ C.𝓓 :=
    ht.upward h (fun _ h ↦ ⟨h.1, fun he ↦ h.2 ⟨hj he.1, he.2⟩⟩) sdiff_subset
  refine ⟨?_, ?_, ?_⟩
  · intro E hE
    obtain ⟨hd, hsmall⟩ := hb E hE
    exact ⟨hd.imp (yes _) (no _), fun h ↦ no _ (hsmall h)⟩
  · intro W hW ε hε
    exact yes {t | ‖n t‖ < ε * Metric.infDist (B t) W} (hcl W hW ε hε)
  · intro hz
    exact C.chart_nonzero_global hD he (ht.upward hz
      (fun _ h ↦ ⟨hj h.1, h.2⟩) (fun _ h ↦ h.1))

#print axioms chart_nonzero_global
#print axioms chart_limit_global
#print axioms chart_limit
#print axioms chart_restrict

end DefinableGradient.ExactGraph
