module

public import DefinableGradient.TransferLimit
public import DefinableGradient.TransferBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Relative errors in the new normal coordinate -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.NormalChart
open Formula Minimum OMinimal

open Time Matrix
variable {𝓢 : OMinimal} {m : ℕ} {p k : ℕ+} {H : ℝ}
  {δ : Point m → ℝ} {U : Set (Point m)} {h : Point m → Point k}
  {N : Point m → Matrix (Fin (m + k.val)) (Fin k) ℝ}
  {P : Point m → Point (m + k.val)} {S : Point m → Mat (m + k.val)}
  {Φ : Point m × Point k → Point (m + k.val)}
  {V : Set (Point (m + k.val))} {Y : Point (m + k.val) → Point m × Point k}
variable {J : Set ℝ} {𝓓 : Set (Set ℝ)} {b : ℝ → Point m} {w n : ℝ → Point k}
  {x : ℝ → Point (m + k.val)}

/-- Lemma 2.47 (nri:s2:chart), projecting eq:chart:quadratic to the last block. -/
theorem normal_error (u : Point m) (y : Point m × Point k) (v : Point k)
    (S : Mat (m + k.val)) (r : ℝ)
    (h : ‖joint y - concatenate u (0 : Point k) -
      toEuclideanLin S⁻¹ (concatenate (0 : Point m) v)‖ ≤ r) :
    ‖y.2 - toEuclideanLin (normalBlock m k S) v‖ ≤ r := by
  let q := joint y - concatenate u (0 : Point k) -
      toEuclideanLin S⁻¹ (concatenate (0 : Point m) v)
  have hb : ‖(unpack m k.val q).2‖ ≤ ‖q‖ := by
    simpa only [cat_unpack] using chart_second_bound (unpack m k.val q).1 (unpack m k.val q).2
  rw [normalBlock_apply]
  simpa only [q,joint,map_sub,unpack_cat,Prod.snd_sub,sub_zero] using hb.trans h

/-- Lemma 2.47 (nri:s2:chart), eq:chart:relative through eq:chart:small. -/
theorem transfer_error (ht : IsTimeFilter J 𝓓) {D : Set ℝ} (hD : D ∈ 𝓓)
    (hH : 1 ≤ H) (hU : U = {u | 0 < δ u})
    (hs : ∀ ε : ℝ, 0 < ε → {t ∈ J | ‖w t‖ < ε * δ (b t)} ∈ 𝓓)
    {A : Mat k} {L : ℝ → Mat k} (hL : HasLimit 𝓓 (J ∩ b ⁻¹' U) L A)
    (he : ∀ t ∈ D, ‖n t - toEuclideanLin (L t) (w t)‖ ≤
      16 * H ^ 4 * (δ (b t))⁻¹ * ‖w t‖ ^ 2) :
    ∀ ε : ℝ, 0 < ε → {t ∈ J | ‖n t - toEuclideanLin A (w t)‖ ≤ ε * ‖w t‖} ∈ 𝓓 := by
  have hp := zero_lt_one.trans_le hH
  intro ε hε
  have hr := hs (ε / (32 * H ^ 4)) (by positivity)
  refine ht.upward (ht.inter hD (ht.inter hr (hL _ (half_pos hε)))) ?_ (fun _ h ↦ h.1)
  rintro t ⟨ht',⟨hj,hsmall⟩,⟨_,hu⟩,hl⟩
  refine ⟨hj,?_⟩
  have hd : 0 < δ (b t) := hU.subset hu
  have h₁ : 16 * H ^ 4 * (δ (b t))⁻¹ * ‖w t‖ ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left hsmall.le (by positivity)).trans_eq ?_
    field_simp
    ring
  have h₂ : ‖toEuclideanLin (L t) (w t) - toEuclideanLin A (w t)‖ ≤ ε / 2 * ‖w t‖ := by
    have he' := (chart_action_bound (L t - A) (w t)).trans
      (mul_le_mul_of_nonneg_right hl.le (norm_nonneg _))
    rw [map_sub] at he'
    exact he'
  refine (norm_sub_le_norm_sub_add_norm_sub _ (toEuclideanLin (L t) (w t)) _).trans ?_
  have hb := he t ht'
  rw [sq, ← mul_assoc] at hb
  exact (add_le_add (hb.trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))) h₂).trans_eq
    (by ring)

#print axioms normal_error
#print axioms transfer_error
end DefinableGradient.NormalChart
