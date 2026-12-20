module

public import DefinableGradient.FrameMatrixDef

/-! # Inversion and the positive square root in Lemma 2.46 -/

@[expose] public section
noncomputable section
open Set WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder
namespace DefinableGradient.NormalChart
open Formula Minimum OMinimal

namespace FrameCalc
variable {m a k : ℕ} {𝓢 : OMinimal} {W : Set (Point m)} {A : Point m → Mat a}

/-- Lemma 2.46 (nri:s2:frame), nonnegativity of a real matrix is
definable by a factorization X = Bᵀ B. -/
theorem nonneg_test (𝓢 : OMinimal) (hk : 0 < k) (ha : 0 < a)
    {v : Point k → Point (a * a)} (hv : Tuple v) :
    Test 𝓢 (fun z ↦ 0 ≤ unflat a a (v z)) := by
  have ht : Test 𝓢 (fun z ↦ ∃ y : Point (a * a),
      unflat a a (v z) = (unflat a a y)ᵀ * unflat a a y) := by
    apply exists_point hk (Nat.mul_pos ha ha)
    have hy := Terms.unpack (a := a) (b := a) (second k (a * a))
    exact (Terms.unpack (hv.lift _)).eq (hy.tr.mul hy) 𝓢
  apply iff_test ht
  intro z
  rw [CStarAlgebra.nonneg_iff_eq_star_mul_self]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨_, hy⟩, fun ⟨B, h⟩ ↦ ⟨flatten B, by rwa [unflat_flatten]⟩⟩

/-- Lemma 2.46 (eq:chart:project), on nonsingular matrices the
polynomial relation XY = I specifies the inverse uniquely. -/
theorem MDef.inv (hA : MDef 𝓢 W A) (hm : 0 < m) (ha : 0 < a)
    (hdet : ∀ u ∈ W, (A u).det ≠ 0) : MDef 𝓢 W (fun u ↦ (A u)⁻¹) := by
  let x := fstCoord m (a * a)
  let y := last m (a * a)
  let d := m + a * a
  have hd : 0 < d := Nat.add_pos_left hm _
  have ht : Test 𝓢 (fun z ↦ ∃ v : Point (a * a), (x z ∈ W ∧ v = flatten (A (x z))) ∧
      unflat a a v * unflat a a (y z) = 1) := by
    apply exists_point hd (Nat.mul_pos ha ha)
    apply Test.conj (graph hA (Nat.add_pos_left hd _) hm ((first m (a * a)).lift _) (second _ _))
    have hB := Terms.unpack (a := a) (b := a) (second d (a * a))
    have hy := Terms.unpack (a := a) (b := a) ((second m (a * a)).lift (a * a))
    exact (hB.mul hy).eq (B := fun _ ↦ (1 : Mat a)) (fun _ _ ↦ Formula.const _) 𝓢
  apply map_of_test
  apply iff_test ht
  intro z
  constructor
  · rintro ⟨_, ⟨hx, rfl⟩, he⟩
    rw [unflat_flatten] at he
    exact ⟨hx, (flatten_decode (y z)).symm.trans (congrArg flatten (inv_eq_right_inv he).symm)⟩
  · rintro ⟨hx, hy⟩
    refine ⟨_, ⟨hx, rfl⟩, ?_⟩
    change y z = flatten (A (x z))⁻¹ at hy
    rw [hy, unflat_flatten, unflat_flatten]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet _ hx))

/-- Lemma 2.46 (nri:s2:frame), the positive square root is the unique
nonnegative solution of the polynomial square equation. -/
theorem MDef.sqrt (hA : MDef 𝓢 W A) (hm : 0 < m) (ha : 0 < a)
    (hpos : ∀ u ∈ W, 0 ≤ A u) : MDef 𝓢 W (fun u ↦ CFC.sqrt (A u)) := by
  let x := fstCoord m (a * a)
  let y := last m (a * a)
  let d := m + a * a
  have hd : 0 < d := Nat.add_pos_left hm _
  have ht : Test 𝓢 (fun z ↦ 0 ≤ unflat a a (y z) ∧ ∃ v : Point (a * a),
      (x z ∈ W ∧ v = flatten (A (x z))) ∧ unflat a a (y z) * unflat a a (y z) = unflat a a v) := by
    apply Test.conj (nonneg_test 𝓢 hd ha (second m (a * a)))
    apply exists_point hd (Nat.mul_pos ha ha)
    apply Test.conj (graph hA (Nat.add_pos_left hd _) hm ((first m (a * a)).lift _) (second _ _))
    have hB := Terms.unpack (a := a) (b := a) (second d (a * a))
    have hy := Terms.unpack (a := a) (b := a) ((second m (a * a)).lift (a * a))
    exact (hy.mul hy).eq hB 𝓢
  apply map_of_test
  apply iff_test ht
  intro z
  constructor
  · rintro ⟨h0, _, ⟨hx, rfl⟩, he⟩
    rw [unflat_flatten] at he
    have heq := (CFC.sqrt_eq_iff _ _ (hpos _ hx) h0).mpr he
    exact ⟨hx, (flatten_decode (y z)).symm.trans (congrArg flatten heq.symm)⟩
  · rintro ⟨hx, hy⟩
    change y z = flatten (CFC.sqrt (A (x z))) at hy
    rw [hy, unflat_flatten]
    exact ⟨CFC.sqrt_nonneg _, _, ⟨hx, rfl⟩, by
      rw [unflat_flatten, CFC.sqrt_mul_sqrt_self _ (hpos _ hx)]⟩

/-- Lemma 2.46 (nri:s2:frame), the definable positive inverse square
root K(A) on positive definite matrices. -/
theorem MDef.inverse_sqrt (hA : MDef 𝓢 W A) (hm : 0 < m) (ha : 0 < a)
    (hpos : ∀ u ∈ W, (A u).PosDef) : MDef 𝓢 W (fun u ↦ CFC.sqrt (A u)⁻¹) :=
  (hA.inv hm ha (fun u hu ↦ (hpos u hu).det_pos.ne')).sqrt hm ha
    (fun u hu ↦ (hpos u hu).inv.posSemidef.nonneg)

/-- Lemma 2.46 (eq:chart:block), normalizing a positive Gram matrix
by its symmetric positive inverse square root. -/
theorem inverse_sqrt_identity {G : Mat a} (hg : G.PosDef) :
    (CFC.sqrt G⁻¹)ᵀ * G * CFC.sqrt G⁻¹ = 1 := by
  let B := CFC.sqrt G⁻¹
  have hpos : 0 ≤ B := CFC.sqrt_nonneg _
  have hsym : Bᵀ = B := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hpos.posSemidef.isHermitian
  have hmul : G * B * B = 1 := by
    rw [Matrix.mul_assoc, show B * B = G⁻¹ from
      CFC.sqrt_mul_sqrt_self _ hg.inv.posSemidef.nonneg]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne')
  change Bᵀ * G * B = 1
  rw [hsym, Matrix.mul_assoc, ← Matrix.inv_eq_left_inv hmul]
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (Matrix.det_ne_zero_of_left_inverse hmul))

#print axioms nonneg_test
#print axioms MDef.inv
#print axioms MDef.sqrt
#print axioms MDef.inverse_sqrt
#print axioms inverse_sqrt_identity

end FrameCalc

end DefinableGradient.NormalChart
