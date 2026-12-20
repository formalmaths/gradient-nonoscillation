module

public import DefinableGradient.VerticalLiftError

/-! # Definable tests after adjoining a vertical coordinate -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits
open Matrix OMinimal Formula Minimum

open NormalChart Vertical

/-- Lemma 3.33 (lem:s3-lift), definable tests after adjoining a
vertical coordinate. The flag is common to the entire quantified tube. -/
theorem vertical_original : VerticalStatement := by
  intro C p e H hH he E hd Y hY
  obtain ⟨O,hO,ho,α,β,θ,flag,ha,hac,hbc,hθ,hcuts,hlo,hhi⟩ :=
    selected C hd hY
  obtain ⟨K,hK⟩ := C.graph.2.2
  let A := max 1 (K : ℝ)
  have hA : 1 ≤ A := le_max_left _ _
  have hl (x) (hx : x ∈ C.U) (b) (hb : b ∈ C.U) :
      ‖C.h x - C.h b‖ ≤ A * ‖x - b‖ := by
    rw [← dist_eq_norm,← dist_eq_norm]
    exact (hK.dist_le_mul x hx b hb).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  let κ := (8 * (2 + A + ‖p‖))⁻¹
  have hκ : κ ∈ Ioo (0 : ℝ) 1 := by
    have hx : 1 < 8 * (2 + A + ‖p‖) := by linarith [norm_nonneg p]
    exact ⟨inv_pos.mpr (zero_lt_one.trans hx),inv_lt_one_of_one_lt₀ hx⟩
  have hb (y) (hy : y ∈ O) := (hcuts y hy).1
  obtain ⟨hdef,hmap⟩ := envelope_def C H ha hb
  obtain ⟨D,hD,hsD,hball⟩ := ball C hH hhi
  refine ⟨D,hD,θ,hθ,κ,hκ,flag,envelope C O α H,hdef,hmap,hsD,
    envelope_limit C hH hb hlo,thin C hY hO ho hac hbc hcuts,?_⟩
  intro t ht b hbu s hs q henv hby hq
  have hy := (C.tube.1 (C.coords t (hsD ht)).1).1
  have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1,hs.2.trans hθ.2⟩
  obtain ⟨_,hx,h1,h2,h3⟩ := perturb C hY hy hbu hκ hs' (hball t ht) hO.1 hby hq
  obtain ⟨hxo,hup,hwidth,_⟩ := hball _ ht _ hx
  have herr := coordinate_error C hY he hA hl hbu (hO.1 hxo) hs.1 h1 h2 h3
  obtain ⟨_,hleft,hright⟩ := quarter hA (norm_nonneg p) hs' (C.width.2.1 _ hy) hwidth herr
  have hlow := below C hb hs'.2 henv hx hxo
  have hu := (hcuts _ hxo).2.2 (label C p e q)
    ⟨hlow.trans hleft,hright.trans ((by linarith [hs.2] : 2 * s < 2 * θ).trans hup)⟩
  rwa [recover C hY q (hO.1 hxo)] at hu

#print axioms vertical_original

end DefinableGradient.Visits
