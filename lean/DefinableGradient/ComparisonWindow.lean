module

public import DefinableGradient.LiftFinishOriginal

/-! # The retained base for the comparison rows -/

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

/-- Lemma 4.12 (nri:rows). The exact retained base uses the strict width test. -/
theorem narrow (hG : G ∈ C.family) (ho : IsOpen G) :
    {b ∈ G | C.a b < ‖b‖} ∈ C.family ∧ IsOpen {b ∈ G | C.a b < ‖b‖} := by
  have hd : C.S.DefSet {b ∈ G | C.a b < ‖b‖} := by
    have ht : Test C.S (fun x ↦ ∃ t : ℝ, (x ∈ C.U ∧ t = C.a x) ∧ x ∈ G ∧ t^2 < ‖x‖^2) := by
      apply exists_real C.positiveDim
      have hp := Nat.succ_pos C.m
      exact (scalar C.width.2.2 hp C.positiveDim (first _ _) (second _ _ 0)).conj
        (((first C.m 1).mem hp C.positiveDim hG.2.1).conj
          ((second _ _ 0).sq.lt (first C.m 1).sq C.S))
    apply iff_test ht
    intro x
    constructor
    · rintro ⟨_,⟨hu,rfl⟩,hx,hs⟩
      exact ⟨hx,(sq_lt_sq₀ (C.width.2.1 _ hu).le (norm_nonneg _)).mp hs⟩
    · rintro ⟨hx,hs⟩
      exact ⟨_,⟨hG.1 hx,rfl⟩,hx,(sq_lt_sq₀ (C.width.2.1 _ (hG.1 hx)).le
        (norm_nonneg _)).mpr hs⟩
  constructor
  · have hh := clearance_original C.toWidth
    obtain ⟨V,hV,hr⟩ := hh.2.2.1.2.1 (1/2) (by norm_num)
    refine hh.1.supersets G hG V hV _ (fun _ h ↦ hG.1 h.1) hd ?_
    rintro b ⟨hb,hv⟩
    change Point C.m at b
    have h := hr b (hG.1 hb) hv
    have hp := C.width.2.1 _ (hG.1 hb)
    rw [Real.norm_of_nonneg hp.le] at h
    exact ⟨hb,by linarith⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx,ha⟩
    have hc := C.width.1.continuousOn.continuousAt (C.base.1.mem_nhds (hG.1 hx))
    exact inter_mem (ho.mem_nhds hx) (hc.eventually_lt continuousAt_id.norm ha)

/-- Lemma 4.12 (nri:rows). Norm decomposition in base and scalar coordinates. -/
theorem split_sq {m : ℕ} (z : Point (m + 1)) :
    ‖z‖^2 = ‖base z‖^2 + (Lift.last z)^2 := by
  have he : pair (base z) (Lift.last z) = z := (splitHomeo m).apply_symm_apply _
  conv_lhs => rw [← he,pair,Fourth.norm_cat]
  change _ + ‖Barrier.scalarIsometry (Lift.last z)‖^2 = _
  rw [Barrier.scalarIsometry.norm_map,Real.norm_eq_abs,sq_abs]

/-- Lemma 4.12 (nri:rows). Compare the two radii and the two weights on the annulus. -/
theorem radii (hy : y ∈ C.annulus) (hb : C.a (base y) < ‖base y‖) :
    ‖y‖ ≤ 2 * ‖base y‖ ∧
    ‖base y‖ ^ ((C.β : ℝ) - 1) ≤ 2 * ‖y‖ ^ ((C.β : ℝ) - 1) := by
  have ha := annular C hy
  have hs : 0 < Lift.last y := ha.2.1.2
  have h := ha.2.2.2.1.trans hb.le
  have hp : 0 < ‖y‖ := by
    exact lt_of_lt_of_le hs ((le_abs_self _).trans (by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ _))
  have hl : ‖y‖ ≤ 2 * ‖base y‖ := by
    rw [← sq_le_sq₀ hp.le (by positivity),split_sq]
    nlinarith [pow_le_pow_left₀ hs.le h 2]
  have hβ : 0 < (C.β : ℝ) := by exact_mod_cast C.flow.hβ.1
  have hβ' : (C.β : ℝ) ≤ 1 := by exact_mod_cast C.flow.hβ.2
  refine ⟨hl,?_⟩
  have hu := Real.rpow_le_rpow_of_nonpos hp hl (sub_nonpos.mpr hβ')
  rw [Real.mul_rpow (by norm_num) (norm_nonneg _)] at hu
  have h₂ : (2 : ℝ)⁻¹ ≤ 2 ^ ((C.β : ℝ) - 1) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [← inv_mul_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans hu

#print axioms narrow
#print axioms split_sq
#print axioms radii

end DefinableGradient.Lift.Comparison
