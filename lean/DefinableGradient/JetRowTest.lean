module

public import DefinableGradient.JetRow

/-! # Graph of each evaluated parameter row -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ProfileJet
open Matrix OMinimal Formula Minimum WithLp

variable (C : Disk)
variable {n : ℕ} {x : Point n → Point (size C)} {s : Point n → Point (C.m * C.m)}

/-- Lemma 3.15(ii) (lem:disk-jet), the row evaluated on an arbitrary
fixed direction. The matrix parameter s is unrestricted. -/
theorem row_test {t : Point n → ℝ} (hn : 0 < n) (hx : Tuple x) (hs : Tuple s) (ht : Term t)
    (c : Point C.m) (Z : Point C.k) :
    Test C.S (fun i ↦ x i ∈ profileDomain C ∧ (C.Du (decode (x i))).det ≠ 0 ∧
      t i = fderiv ℝ (profile C) (decode (x i))
        (C.row (decode (x i)) (unflat C.m C.m (s i)) c Z)) := by
  let d := size C
  let a := C.m * d
  let b := C.m * C.m
  let g := gradient (profile C ∘ coordinates C.m C.k.val)
  have hd : 0 < d := Nat.add_pos_left C.positiveDim _
  have hp := (blocks (m := C.m) (k := C.k.val) hx).2.2.1
  have h : Test C.S (fun i ↦
      ∃ j : Point a, (x i ∈ domain C ∧ j = flatten (differential C (x i))) ∧
      ∃ v : Point b, (x i ∈ domain C ∧ (C.Du (decode (x i))).det ≠ 0 ∧
        v = flatten (C.Du (decode (x i)))⁻¹) ∧
      ∃ l : Point d, (x i ∈ profileDomain C ∧ l = g (x i)) ∧
        t i = evaluate C (decode (x i)).2.2.1 (unflat C.m C.m (s i))
          (unflat C.m d j) (unflat C.m C.m v) l c Z) := by
    apply exists_point hn (Nat.mul_pos C.positiveDim hd)
    have h₁ := Nat.add_pos_left hn a
    apply (graph (differential_def C) h₁ hd (hx.lift a) (second _ a)).conj
    apply exists_point h₁ (Nat.mul_pos C.positiveDim C.positiveDim)
    have h₂ := Nat.add_pos_left h₁ b
    apply (inverse_test C h₂ ((hx.lift a).lift b) (second _ b)).conj
    apply exists_point h₂ hd
    have h₃ := Nat.add_pos_left h₂ d
    apply (graph (profile_def C).2 h₃ hd (((hx.lift a).lift b).lift d) (second _ d)).conj
    exact (((ht.lift a).lift b).lift d).eq (row_term C (((hp.lift a).lift b).lift d)
      (((hs.lift a).lift b).lift d) (((second n a).lift b).lift d)
      ((second _ b).lift d) (second _ d) c Z) C.S
  apply iff_test h
  intro i
  constructor
  · rintro ⟨_,⟨_,rfl⟩,_,⟨_,hdet,rfl⟩,_,⟨hi,rfl⟩,he⟩
    rw [unflat_flatten,unflat_flatten] at he
    exact ⟨hi,hdet,he.trans (evaluate_eq C hi _ c Z)⟩
  · rintro ⟨hi,hdet,he⟩
    refine ⟨_,⟨hi.1,rfl⟩,_,⟨hi.1,hdet,rfl⟩,_,⟨hi,rfl⟩,?_⟩
    rw [unflat_flatten,unflat_flatten]
    exact he.trans (evaluate_eq C hi _ c Z).symm

#print axioms row_test

end DefinableGradient.NormalChart.ProfileJet
