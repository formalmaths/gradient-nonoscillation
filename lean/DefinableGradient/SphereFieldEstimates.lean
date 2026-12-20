module

public import DefinableGradient.SphereFieldSpeed

/-! # The two sphere error estimates with one constant -/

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

/-- Lemma 4.7 (lem:sphere-field, nri:cap:field and eq:sphere-packet).
Choose the same κ and W for both estimates. For the second estimate
first use τ = 2λ, then restrict to 2λα ≤ ε. -/
theorem estimates :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∃ W ∈ C.polarFamily, W ⊆ smallDomain C ∧
    (∀ t ∈ sphere C, t.1 ∈ W →
      let s := t.1 (Fin.last C.m)
      let b := OMinimal.fstCoord C.m 1 t.1
      let χ := ‖t.1‖ ^ ((C.β : ℝ) - 1)
      ‖L.ePar t‖ + ‖L.ePerp t‖ ≤ κ * s * (‖fderiv ℝ C.N b (L.b t)‖ + χ * ‖L.Y t‖) +
        κ * s * (χ + ‖fderiv ℝ C.N b‖) * s⁻¹ * ‖L.p t‖) ∧
    (∀ ε : ℝ, 0 < ε → ∃ E ∈ C.polarFamily, E ⊆ W ∧
      ∀ t ∈ sphere C, t.1 ∈ E → ‖L.ePar t‖ + ‖L.ePerp t‖ ≤
        ε * (L.a t.1)⁻¹ * ‖L.p t‖ + κ * L.a t.1 * ‖fderiv ℝ L.ψ t.1 (L.Y t)‖) := by
  obtain ⟨l,hl,W,hw,hs,h⟩ := absorbed C L
  have hβ : 0 < (C.β : ℝ) := by exact_mod_cast C.flow.hβ.1
  let κ := 2 * l * (1 + (C.β : ℝ)⁻¹)
  have h₀ : 1 ≤ 2 * l := by linarith
  have h₁ := zero_lt_one.trans_le h₀
  have hκ : 2 * l ≤ κ := le_mul_of_one_le_right h₁.le
    (le_add_of_nonneg_right (inv_pos.mpr hβ).le)
  refine ⟨κ,h₀.trans hκ,W,hw,hs,?_,?_⟩
  · intro t ht hy s b χ
    have he := h t ht hy κ hκ
    unfold alpha at he
    rw [← mul_assoc κ] at he
    exact he
  intro ε hε
  obtain ⟨V,hv,hα⟩ := alpha_small C (div_pos hε h₁)
  refine ⟨_,(PolarTests.complete C).inter_mem hw hv,inter_subset_left,?_⟩
  intro t ht hy
  have ha : 2 * l * alpha C t.1 ≤ ε := (le_div_iff₀' h₁).mp (hα _ hy.2)
  have hp : 0 < t.1 (Fin.last C.m) := ht.1.1.2
  rw [L.radius _ ht.1.1,add_comm (ε * _ * ‖L.p t‖)]
  refine (h t ht hy.1 (2*l) le_rfl).trans (add_le_add ?_ ?_)
  · refine (mul_le_mul_of_nonneg_left (speed C L ht) (mul_nonneg h₁.le hp.le)).trans_eq ?_
    unfold κ
    ring
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (inv_pos.mpr hp).le)
    (norm_nonneg _)

#print axioms estimates

end DefinableGradient.Polar.Comparison
