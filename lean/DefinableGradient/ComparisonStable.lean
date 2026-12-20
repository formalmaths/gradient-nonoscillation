module

public import DefinableGradient.ComparisonProduct

/-! # The two stable comparison-row estimates -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Comparison
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace Sample
variable (C : DataLift) {b c w : Point C.m} {y z v : Point (C.m + 1)}
    {G : Set (Point C.m)} {Λ : ℝ}
    {E : Point C.m → Mat (C.m + 1)} {L : Point (C.m + 1) → Mat (C.m + 1)}
    {j : Fin (C.m + 1)}

/-- Lemma 4.12 (nri:rows, nri:stable). Insert the product-metric correction
into the ordinary row estimate and pass to the largest absolute row. -/
theorem stable (hΛ : 1 ≤ Λ)
    (hm : ∀ b ∈ C.W, max ‖fderiv ℝ C.P b‖ (max ‖C.M (C.P b)‖ ‖(C.g b)⁻¹‖) ≤ Λ ∧
      ‖fderiv ℝ (C.M ∘ C.P) b‖ ≤ Λ * ‖b‖ ^ ((C.β : ℝ) - 1))
    (σ : Fin (dim C.m C.k) → Fin C.m → Fin C.q)
    (hσ : ∀ x ∈ C.O, ∀ i l, C.f x (σ i l) = jacobian C.P (base x) i l)
    (τ : Fin (C.m + 1) → Fin C.q)
    (hτ : ∀ x ∈ C.O, ∀ j, C.f x (τ j) =
      (‖x‖ ^ ((C.β : ℝ) - 1) • x : Point (C.m + 1)) j)
    (hG : G ∈ C.family) (ho : IsOpen G)
    (hc : ContDiffOn ℝ 1 E G) (hdet : ∀ x ∈ G, 0 < (E x).det)
    (hL : ∀ x ∈ cylinder G (Ioi 0), L x = E (base x) * C.proj x)
    (hj : Jet C G E L) (hcov : Cover C G L) (hsu : G ⊆ C.W) (hy : y ∈ C.annulus)
    (hb : base y ∈ G) (hr : C.a (base y) < ‖base y‖)
    (v z : Point (C.m + 1)) (j : Fin (C.m + 1))
    (hz : ⟪base z, toEuclideanLin (C.g (base y)) (base z)⟫ + (Lift.last z) ^ 2 ≤ 1) :
    |row L j y z| ≤ Real.sqrt Λ * C.κ ∧
    |Lift.last y * dual C L j y v z + Lift.last v * row L j y z| ≤
      rowConstant C Λ * sSup (Set.range (fun i ↦ |row L i y v|)) := by
  have hi := (max_le_iff.mp (max_le_iff.mp (hm _ (hsu hb)).1).2).2
  obtain ⟨hw,hz'⟩ := unit C (hG.1 hb) hi hΛ hz
  refine ⟨row_bound C G E L hj y hy hb Λ z hz' j,?_⟩
  let Γ := correction C.g (base y) (base z) (base v)
  let V := toEuclideanLin (L y) v
  let B := Real.sqrt (((dim C.m C.k).val : ℝ) * C.m) + 3 * Real.sqrt (C.m + 1 : ℝ) / C.β
  let R := sSup (Set.range (fun i ↦ |row L i y v|))
  let T := 1 + Real.sqrt C.m * C.K
  have hβ : 0 < (C.β : ℝ) := by exact_mod_cast C.flow.hβ.1
  have hk : 0 ≤ C.κ := by unfold DataLift.κ; positivity
  have hK : 0 ≤ C.K := by unfold DataLift.K; positivity
  have hT : 0 ≤ T := by unfold T; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hΛ' := zero_lt_one.trans_le hΛ
  have hs : 0 < Lift.last y := (annular C hy).2.1.2
  have hmax (i) : |row L i y v| ≤ R :=
    le_csSup (finite_range _).bddAbove (mem_range_self i)
  have hV : ‖V‖ ≤ Real.sqrt (C.m + 1 : ℝ) * R := by
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_add]
    exact FrameWeighted.column_bound V ((abs_nonneg _).trans (hmax j)) hmax
  have hrow : |row L j y (pair Γ 0)| ≤ C.κ * ‖Γ‖ := by
    rw [← Real.norm_eq_abs]
    have h : ‖toEuclideanLin (L y) (horizontal Γ)‖ ≤ C.κ * ‖horizontal Γ‖ :=
      Freezing.action (hj y hy hb ⟨0,C.positiveDim⟩).1 _
    rw [horizontal_norm] at h
    exact (PiLp.norm_apply_le _ j).trans h
  have hΓ : Lift.last y * ‖Γ‖ ≤ Λ^4 * C.κ * ‖base z‖ * B * ‖V‖ :=
    scaled_correction C hΛ hm σ hσ τ hτ hcov hsu hy hb hr v (base z)
  have hc' : |Lift.last y * row L j y (pair Γ 0)| ≤
      C.κ * (Λ^4 * C.κ * Real.sqrt Λ * B * ‖V‖) := by
    rw [abs_mul,abs_of_pos hs]
    refine (mul_le_mul_of_nonneg_left hrow hs.le).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left (hΓ.trans ?_) hk
    have hw' := hw.trans hz'
    gcongr
  have ha := ordinary C hG ho hc hdet hL hj hy hb v z j
  have ha' : T * ‖z‖ * ‖V‖ ≤ T * Real.sqrt Λ * ‖V‖ := by gcongr
  unfold dual
  rw [mul_sub,sub_add_eq_add_sub]
  refine (abs_sub _ _).trans ((add_le_add (ha.trans ha') hc').trans ?_)
  have he : 0 ≤ (T + Λ^4 * C.κ^2 * B) * Real.sqrt Λ := by positivity
  refine le_trans (b := (T + Λ^4 * C.κ^2 * B) * Real.sqrt Λ *
    (Real.sqrt (C.m + 1 : ℝ) * R)) ?_ ?_
  · exact le_trans (by apply le_of_eq; ring) (mul_le_mul_of_nonneg_left hV he)
  · change _ ≤ Real.sqrt (((C.m : ℝ) + 1) * Λ) * (T + Λ^4 * C.κ^2 * B) * R
    rw [Real.sqrt_mul (by positivity)]
    exact le_of_eq (by ring)

#print axioms stable

end DefinableGradient.Lift.Comparison
