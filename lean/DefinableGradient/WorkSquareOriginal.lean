module

public import DefinableGradient.WorkSquareMu

/-! # Pointwise estimates on a full energy level -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels
open Matrix OMinimal Formula Minimum

open WorkSquare

/-- Lemma 3.28 (lem:work-square), pointwise estimates on a full level.
The four clauses use the same R and the same W, with B as in the paper. -/
theorem work_square_original : WorkSquareStatement := by
  intro C B hB
  let r := 1 + 8 * B ^ 2
  let δ := (64 * B * r)⁻¹
  let ε := (16 * B)⁻¹
  have h₀ := (constants C hB).1
  have h₁ := zero_lt_one.trans_le h₀
  obtain ⟨hr,hδ,hd,hBd,hrd⟩ := tolerances h₀
  have hp : 0 < ε := by unfold ε; positivity
  obtain ⟨W,hW,hs,hw⟩ := cut C h₁ hδ hp
  refine ⟨2 * r,hr,W,hW,hs,?_⟩
  intro z hz E he
  obtain ⟨hv,hc,hfield⟩ := hw z hz
  obtain ⟨hq,hZ,hY⟩ := raw C hv he hB hfield
  obtain ⟨ht,hvw⟩ := compare_rows C hv he hδ hc hY
  have ha := C.width.2.1 _ (actual C hv he).2.2.1
  have hsq := (C.square z hv E he).1
  let v := C.a z.1 * ‖fderiv ℝ C.j z.1 (C.Y z)‖
  obtain ⟨hv₁,hw₁,hv₂⟩ := source hsq (show 0 ≤ v by positivity) hd hvw
  have hq' : 7 * C.sq z ^ 2 / 16 - B * (C.a z.1 * C.p z) * C.sq z ≤ C.Q z := by
    rw [← mul_assoc B]
    exact hq
  have hlow := (young hsq h₁.le hBd (ht.trans hv₁) hq').2
  obtain ⟨hwp,hl,hu⟩ := denominator C hv he
  have hfinal := (divided hsq hwp hl hu hw₁ hrd hlow).2
  refine ⟨hq,hZ,?_,?_⟩
  · rw [mul_assoc (2 : ℝ)]
    exact hv₂
  · rw [mul_assoc (2 * r)]
    exact hfinal

#print axioms work_square_original

end DefinableGradient.Levels
