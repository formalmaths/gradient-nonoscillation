module

public import DefinableGradient.JetJacobian

/-! # The nonsingularity condition on the jet -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ProfileJet
open Matrix OMinimal Formula Minimum WithLp

variable (C : Disk)
open FrameCalc

/-- Lemma 3.15 (lem:disk-jet), the last m columns of a matrix J. -/
def finalBlock (J : Matrix (Fin C.m) (Fin (size C)) ℝ) : Mat C.m :=
  Matrix.of fun i j ↦ toEuclideanLin J
    (jetVector (m := C.m) (k := C.k.val) (0, 0, 0, 0, EuclideanSpace.single j 1)) i

/-- Lemma 3.15(i) (lem:disk-jet), the final block of D𝓡 is Dᵤ𝓡. -/
theorem final_eq {x} (hx : x ∈ domain C) :
    finalBlock C (differential C x) = C.Du (decode x) := by
  ext i j
  rw [finalBlock,Matrix.of_apply,differential_apply C hx,← last_apply C
    (show decode x ∈ C.𝓥 from hx)]
  change (C.Du (decode x) *ᵥ Pi.single j 1) i = _
  rw [mulVec_single_one]
  rfl

/-- Lemma 3.15(i) (lem:disk-jet), polynomial entries in the final block. -/
theorem final_terms {n : ℕ} {v : Point n → Point (C.m * size C)} (hv : Tuple v) :
    Terms (fun x ↦ finalBlock C (unflat C.m (size C) (v x))) := by
  intro i j
  let a : Point (size C) :=
    jetVector (m := C.m) (k := C.k.val) (0,0,0,0,EuclideanSpace.single j 1)
  have h : Tuple (fun _ : Point n ↦ a) := fun l ↦ Formula.const (a l)
  exact action_terms hv h i

/-- Lemma 3.15(i,ii) (lem:disk-jet), determinant as a polynomial. -/
theorem det_term {m n : ℕ} {M : Point n → Mat m} (hm : Terms M) :
    Term (fun x ↦ (M x).det) := by
  simp only [Matrix.det_apply']
  apply Term.sum
  intro σ
  apply Term.mul (Formula.const _)
  exact Rows.product_term fun i ↦ hm (σ i) i

/-- Lemma 3.15(i) (lem:disk-jet, eq:disk:parameter), nonsingularity
of the last derivative is definable on the domain. -/
theorem simple_test :
    Test C.S (fun x : Point (size C) ↦ decode x ∈ C.𝓥 ∧ (C.Du (decode x)).det ≠ 0) := by
  have h := C.positiveDim
  have hn : 0 < size C := Nat.add_pos_left h _
  let b := C.m * size C
  have ht : Test C.S (fun x ↦ ∃ v : Point b, (x ∈ domain C ∧ v = flatten (differential C x)) ∧
      (finalBlock C (unflat C.m (size C) v)).det ≠ 0) := by
    apply exists_point hn (Nat.mul_pos h hn)
    apply (graph (differential_def C) (Nat.add_pos_left hn b) hn (first _ _) (second _ b)).conj
    exact ((det_term (final_terms C (second _ b))).eq (Formula.const 0) C.S).neg
  apply iff_test ht
  intro x
  constructor
  · rintro ⟨_,⟨hx,rfl⟩,hd⟩
    rw [unflat_flatten,final_eq C hx] at hd
    exact ⟨hx,hd⟩
  · rintro ⟨hx,hd⟩
    exact ⟨_,⟨hx,rfl⟩,by rw [unflat_flatten,final_eq C hx]; exact hd⟩

#print axioms finalBlock
#print axioms final_eq
#print axioms final_terms
#print axioms det_term
#print axioms simple_test

end DefinableGradient.NormalChart.ProfileJet
