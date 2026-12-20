module

public import DefinableGradient.SphereFieldErrors

/-! # Absorbing the transverse error -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Comparison
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {n : ℕ} {u : Point n → Point (C.m + 1)} {z : Point n → Point C.k}
  {p : Point (C.m + 1) × Point C.k}

open InnerProductSpace
variable {m k : ℕ}

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-first). Insert the
shape bound and separate the coefficient α of the angular speed.
Here l is the manuscript's λ = 4Hθ. -/
theorem first_bound {s θ H χ A B Y Z V : ℝ} (hs : 0 < s) (hθ : 1 ≤ θ) (hH : 1 ≤ H)
    (hχ : 0 ≤ χ) (ha : 0 ≤ A) (hb : 0 ≤ B) (hz : 0 ≤ Z) (hv : V ≤ 2 * Y + s * Z) :
    let l := 4 * H * θ
    2 * H * (θ * s * (A + s * B * Z) + θ * s * χ * V) ≤
      l * s * (A + χ * Y) + l * (s * (χ+B)) * s * Z := by
  have hh := zero_le_one.trans hH
  have ht := zero_le_one.trans hθ
  dsimp only
  have hm := mul_le_mul_of_nonneg_left hv (show 0 ≤ 2 * H * θ * s * χ by positivity)
  have he : 0 ≤ 2 * H * θ * s * (A + s * (χ+B) * Z) := by positivity
  linarith only [hm,he]

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-absorbed). Use
2λα ≤ 1 to absorb the transverse error and then enlarge 2λ to τ. -/
theorem absorb {l α s X Y Z P E τ : ℝ} (hs : 0 < s) (hl : 1 ≤ l)
    (ha : 0 ≤ α) (hx : 0 ≤ X) (hp : 0 ≤ P) (he : 0 ≤ E)
    (hsmall : 2 * l * α ≤ 1) (hfirst : E ≤ l * s * X + l * α * s * Z)
    (hz : s * Z ≤ s⁻¹ * P + Y) (hy : Y ≤ E) (ht : 2 * l ≤ τ) :
    E ≤ τ * s * X + τ * α * s⁻¹ * P := by
  have h₀ := zero_le_one.trans hl
  have h₁ := mul_le_mul_of_nonneg_left (hz.trans (add_le_add le_rfl hy))
    (mul_nonneg h₀ ha)
  have h₂ := mul_le_mul_of_nonneg_right hsmall he
  have h₃ := mul_le_mul_of_nonneg_right ht (show 0 ≤ s * X + α * s⁻¹ * P by positivity)
  linarith only [h₁,h₂,h₃,hfirst]

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-absorbed). The uniform
comparison on W for every τ ≥ 2λ, before the choice of κ. -/
theorem absorbed :
    ∃ l : ℝ, 1 ≤ l ∧ ∃ W ∈ C.polarFamily, W ⊆ smallDomain C ∧
      ∀ p ∈ sphere C, p.1 ∈ W → ∀ τ : ℝ, 2 * l ≤ τ →
        let b := fstCoord C.m 1 p.1
        let s := p.1 (Fin.last C.m)
        ‖L.ePar p‖ + ‖L.ePerp p‖ ≤
          τ * s * (‖fderiv ℝ C.N b (L.b p)‖ + ‖p.1‖ ^ ((C.β : ℝ)-1) * ‖L.Y p‖) +
          τ * alpha C p.1 * s⁻¹ * ‖L.p p‖ := by
  obtain ⟨θ,hθ,hshape⟩ := shape C L
  let l := 4 * C.H * θ
  have hH := C.bounds.1
  have hl : 1 ≤ l := one_le_mul_of_one_le_of_one_le (by linarith) hθ
  obtain ⟨W,hw,hsub,h⟩ := choose_W C hθ hl
  refine ⟨l,hl,W,hw,hsub,?_⟩
  intro p hp hy τ ht b s
  obtain ⟨hP,hα,hsep⟩ := h _ hy
  have hs : 0 < s := hp.1.1.2
  have h₀ : 0 ≤ alpha C p.1 := mul_nonneg hs.le (by positivity)
  have h₁ : alpha C p.1 ≤ 1 :=
    (le_mul_of_one_le_left h₀ (show 1 ≤ 2 * l by linarith)).trans hα
  have hZ : s * ‖L.Z p‖ ≤ s⁻¹ * ‖L.p p‖ + ‖L.ePerp p‖ := by
    have he := (L.errors p hp).2
    rw [L.radius _ hp.1.1] at he
    have hh := (congrArg norm he).trans_le (norm_add_le _ _)
    rw [norm_smul,Real.norm_of_nonneg hs.le,norm_smul,norm_neg,Real.norm_of_nonneg
      (inv_pos.mpr hs).le] at hh
    exact hh
  refine absorb hs hl h₀ (by positivity) (norm_nonneg _) (by positivity) hα ?_ hZ
    (le_add_of_nonneg_left (norm_nonneg _)) ht
  refine (error_sum C L hp).trans ((mul_le_mul_of_nonneg_left (hshape p hp hP h₁ hsep)
    (show 0 ≤ 2 * C.H by linarith)).trans ?_)
  exact first_bound hs hθ hH (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (velocity_norm C L hp)

#print axioms first_bound
#print axioms absorb
#print axioms absorbed

end DefinableGradient.Polar.Comparison
