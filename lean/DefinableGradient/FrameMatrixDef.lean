module

public import DefinableGradient.RankJacobian
public import Mathlib.Analysis.Matrix.Order

/-! # Definable matrix operations for the normal projection in Lemma 2.46 -/

@[expose] public section
noncomputable section
open Set WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder
namespace DefinableGradient.NormalChart
open Formula Minimum OMinimal

namespace FrameCalc
variable {m a b c r s k : ℕ} {𝓢 : OMinimal} {W : Set (Point m)}

/-- Lemma 2.46 (nri:s2:frame), polynomial dependence of matrix entries. -/
def Terms (A : Point k → Matrix (Fin a) (Fin b) ℝ) : Prop :=
  ∀ i j, Term (fun z ↦ A z i j)

/-- Lemma 2.46 (nri:s2:frame), each matrix entry is a flattened coordinate. -/
theorem Terms.unpack {v : Point k → Point (a * b)} (hv : Tuple v) :
    Terms (fun z ↦ unflat a b (v z)) := fun i j ↦ hv (finProdFinEquiv (i,j))

/-- Lemma 2.46 (nri:s2:frame), the transpose permutes the entries. -/
theorem Terms.tr {A : Point k → Matrix (Fin a) (Fin b) ℝ} (h : Terms A) :
    Terms (fun z ↦ (A z)ᵀ) := fun i j ↦ h j i

/-- Lemma 2.46 (nri:s2:frame), product entries are finite polynomial sums. -/
theorem Terms.mul {A : Point k → Matrix (Fin a) (Fin b) ℝ}
    {B : Point k → Matrix (Fin b) (Fin c) ℝ} (ha : Terms A) (hb : Terms B) :
    Terms (fun z ↦ A z * B z) := fun i j ↦
  Term.sum (p := fun l z ↦ A z i l * B z l j) (fun l ↦ (ha i l).mul (hb l j))

/-- Lemma 2.46 (nri:s2:frame), equality of polynomial matrices. -/
theorem Terms.eq {A B : Point k → Matrix (Fin a) (Fin b) ℝ} (ha : Terms A) (hb : Terms B)
    (𝓢 : OMinimal) : Test 𝓢 (fun z ↦ A z = B z) := by
  apply iff_test (Test.all _ (fun i ↦ Test.all _ (fun j ↦ (ha i j).eq (hb i j) 𝓢)))
  exact fun z ↦ ⟨fun h ↦ Matrix.ext h, fun h i j ↦ congrArg (fun A ↦ A i j) h⟩

/-- Lemma 2.46 (nri:s2:frame), inverse of the flattening identity. -/
theorem flatten_decode (v : Point (a * b)) : flatten (unflat a b v) = v := by
  apply PiLp.ext
  intro i
  exact congrArg (fun j ↦ v j) (finProdFinEquiv.apply_symm_apply i)

/-- Lemma 2.46 (nri:s2:frame), definability with the paper's rectangular
matrix encoding. -/
def MDef (𝓢 : OMinimal) (W : Set (Point m)) (A : Point m → Matrix (Fin a) (Fin b) ℝ) :=
  𝓢.DefMap W (flatten ∘ A)

/-- Lemma 2.46 (eq:chart:project), any constant matrix on a definable base. -/
theorem MDef.const (hm : 0 < m) (hw : 𝓢.DefSet W) (D : Matrix (Fin a) (Fin b) ℝ) :
    MDef 𝓢 W (fun _ ↦ D) := by
  apply map_of_test
  exact ((first m (a * b)).mem (Nat.add_pos_left hm _) hm hw).conj
    ((second m (a * b)).eq (fun _ ↦ Formula.const _) 𝓢)

/-- Lemma 2.46 (eq:chart:project), form polynomial expressions in two
definable matrices by projection of their two graph constraints. -/
theorem MDef.combine {a' b' : ℕ} {A : Point m → Matrix (Fin a) (Fin b) ℝ}
    {B : Point m → Matrix (Fin a') (Fin b') ℝ} (hA : MDef 𝓢 W A) (hB : MDef 𝓢 W B)
    (hm : 0 < m) (ha : 0 < a * b) (hb : 0 < a' * b')
    (F : Matrix (Fin a) (Fin b) ℝ → Matrix (Fin a') (Fin b') ℝ → Matrix (Fin r) (Fin s) ℝ)
    (hF : ∀ {k : ℕ} {X : Point k → Matrix (Fin a) (Fin b) ℝ}
      {Y : Point k → Matrix (Fin a') (Fin b') ℝ}, Terms X → Terms Y →
      Terms (fun z ↦ F (X z) (Y z))) : MDef 𝓢 W (fun u ↦ F (A u) (B u)) := by
  let x := fstCoord m (r * s)
  let y := last m (r * s)
  let d := m + r * s
  have hd : 0 < d := Nat.add_pos_left hm _
  have hda := Nat.add_pos_left hd (a * b)
  have ht : Test 𝓢 (fun z ↦ ∃ v : Point (a * b), (x z ∈ W ∧ v = flatten (A (x z))) ∧
      ∃ w : Point (a' * b'), (x z ∈ W ∧ w = flatten (B (x z))) ∧
      unflat r s (y z) = F (unflat a b v) (unflat a' b' w)) := by
    apply exists_point hd ha
    apply Test.conj (graph hA hda hm ((first m (r * s)).lift _) (second _ _))
    apply exists_point hda hb
    apply Test.conj (graph hB (Nat.add_pos_left hda _) hm
      (((first m (r * s)).lift _).lift _) (second _ _))
    exact (Terms.unpack (((second m (r * s)).lift (a * b)).lift (a' * b'))).eq
      (hF (Terms.unpack ((second d (a * b)).lift (a' * b'))) (Terms.unpack (second _ _))) 𝓢
  apply map_of_test
  apply iff_test ht
  intro z
  constructor
  · rintro ⟨_, ⟨hx, rfl⟩, _, ⟨_, rfl⟩, he⟩
    rw [unflat_flatten, unflat_flatten] at he
    exact ⟨hx, (flatten_decode (y z)).symm.trans (congrArg flatten he)⟩
  · rintro ⟨hx, hy⟩
    refine ⟨_, ⟨hx, rfl⟩, _, ⟨hx, rfl⟩, ?_⟩
    change y z = flatten (F (A (x z)) (B (x z))) at hy
    rw [hy, unflat_flatten, unflat_flatten, unflat_flatten]

/-- Lemma 2.46 (eq:chart:project), product of definable rectangular matrices. -/
theorem MDef.mul {A : Point m → Matrix (Fin a) (Fin b) ℝ}
    {B : Point m → Matrix (Fin b) (Fin c) ℝ} (hA : MDef 𝓢 W A) (hB : MDef 𝓢 W B)
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    MDef 𝓢 W (fun u ↦ A u * B u) :=
  hA.combine hB hm (Nat.mul_pos ha hb) (Nat.mul_pos hb hc) (fun x y ↦ x * y)
    (fun hx hy ↦ hx.mul hy)

/-- Lemma 2.46 (eq:chart:project), transpose of a definable matrix. -/
theorem MDef.tr {A : Point m → Matrix (Fin a) (Fin b) ℝ} (hA : MDef 𝓢 W A)
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) : MDef 𝓢 W (fun u ↦ (A u)ᵀ) :=
  hA.combine hA hm (Nat.mul_pos ha hb) (Nat.mul_pos ha hb) (fun x _ ↦ xᵀ)
    (fun hx _ ↦ hx.tr)

/-- Lemma 2.46 (eq:chart:project), difference of two definable matrices. -/
theorem MDef.sub {A B : Point m → Matrix (Fin a) (Fin b) ℝ}
    (hA : MDef 𝓢 W A) (hB : MDef 𝓢 W B) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) :
    MDef 𝓢 W (fun u ↦ A u - B u) :=
  hA.combine hB hm (Nat.mul_pos ha hb) (Nat.mul_pos ha hb) (fun x y ↦ x - y)
    (fun hx hy i j ↦ (hx i j).sub (hy i j))

#print axioms Terms
#print axioms Terms.unpack
#print axioms Terms.tr
#print axioms Terms.mul
#print axioms Terms.eq
#print axioms flatten_decode
#print axioms MDef
#print axioms MDef.const
#print axioms MDef.combine
#print axioms MDef.mul
#print axioms MDef.tr
#print axioms MDef.sub

end FrameCalc

end DefinableGradient.NormalChart
