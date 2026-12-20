module

public import DefinableGradient.JetFamily

/-! # Cramer's rule on the simple parameter set -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ProfileJet
open Matrix OMinimal Formula Minimum WithLp

open FrameCalc

/-- Lemma 3.15(ii) (lem:disk-jet). Each entry of the adjugate is
a determinant with one row replaced by a coordinate vector. -/
theorem adjugate_terms {m n : ℕ} {M : Point n → Mat m} (hm : Terms M) :
    Terms (fun x ↦ (M x).adjugate) := by
  intro i j
  simp only [adjugate_apply]
  apply det_term
  intro k l
  by_cases h : k = j
  · subst k
    simp only [updateRow_self]
    exact Formula.const _
  · simp only [updateRow_ne h]
    exact hm k l

/-- Lemma 3.15(ii) (lem:disk-jet), Cramer's rule with the denominator
cleared on precisely the nonsingular locus. -/
theorem cramer_test {m n : ℕ} {M : Point n → Mat m} {v : Point n → Point (m * m)}
    (S : OMinimal) (hm : Terms M) (hv : Tuple v) :
    Test S (fun x ↦ (M x).det ≠ 0 ∧ v x = flatten (M x)⁻¹) := by
  have hd := det_term hm
  have hl : Terms (fun x ↦ (M x).det • unflat m m (v x)) :=
    fun i j ↦ hd.mul (Terms.unpack hv i j)
  apply iff_test (((hd.eq (Formula.const 0) S).neg).conj (hl.eq (adjugate_terms hm) S))
  intro x
  apply and_congr_right
  intro hx
  rw [Matrix.inv_def,Ring.inverse_eq_inv']
  constructor
  · intro he
    rw [← he,inv_smul_smul₀ hx,flatten_decode]
  · intro he
    rw [he,unflat_flatten,smul_inv_smul₀ hx]

/-- Lemma 3.15(ii) (lem:disk-jet), applying the polynomial inverse
test to Dᵤ𝓡, whose entries are columns of the full derivative. -/
theorem inverse_test (C : Disk) {n : ℕ} {x : Point n → Point (size C)}
    {v : Point n → Point (C.m * C.m)} (hn : 0 < n) (hx : Tuple x) (hv : Tuple v) :
    Test C.S (fun t ↦ x t ∈ domain C ∧ (C.Du (decode (x t))).det ≠ 0 ∧
      v t = flatten (C.Du (decode (x t)))⁻¹) := by
  have hd : 0 < size C := Nat.add_pos_left C.positiveDim _
  let a := C.m * size C
  have ht : Test C.S (fun t ↦ ∃ j : Point a,
      (x t ∈ domain C ∧ j = flatten (differential C (x t))) ∧
        (finalBlock C (unflat C.m (size C) j)).det ≠ 0 ∧
        v t = flatten (finalBlock C (unflat C.m (size C) j))⁻¹) := by
    apply exists_point hn (Nat.mul_pos C.positiveDim hd)
    exact (graph (differential_def C) (Nat.add_pos_left hn a) hd
      (hx.lift a) (second n a)).conj (cramer_test C.S (final_terms C (second n a)) (hv.lift a))
  apply iff_test ht
  intro t
  constructor
  · rintro ⟨_,⟨h,rfl⟩,he⟩
    rw [unflat_flatten,final_eq C h] at he
    exact ⟨h,he⟩
  · rintro ⟨h,he⟩
    exact ⟨_,⟨h,rfl⟩,by rw [unflat_flatten,final_eq C h]; exact he⟩

#print axioms adjugate_terms
#print axioms cramer_test
#print axioms inverse_test

end DefinableGradient.NormalChart.ProfileJet
