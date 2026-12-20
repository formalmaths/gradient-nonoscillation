module

public import DefinableGradient.JetRowTest

/-! # All components of the profile and the derivative row -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ProfileJet
open Matrix OMinimal Formula Minimum WithLp

variable (C : Disk)
variable {n : ℕ} {x : Point n → Point (size C)} {s : Point n → Point (C.m * C.m)}

/-- Lemma 3.15(ii) (lem:disk-jet), Df Q on the two coordinate bases. -/
def values (ν : Jet C.m C.k) (S : Mat C.m) :=
  let r := fun c Z ↦ fderiv ℝ (profile C) ν (C.row ν S c Z)
  ((toLp 2 fun i ↦ r (EuclideanSpace.single i 1) 0 : Point C.m),
   (toLp 2 fun i ↦ r 0 (EuclideanSpace.single i 1) : Point C.k))

/-- Lemma 3.15(ii) (lem:disk-jet), all components of the profile
and its row on the same parameter and matrix. -/
theorem values_test {t : Point n → ℝ} {a : Point n → Point C.m} {b : Point n → Point C.k}
    (hn : 0 < n) (hx : Tuple x) (hs : Tuple s) (ht : Term t) (ha : Tuple a) (hb : Tuple b) :
    Test C.S (fun i ↦ decode (x i) ∈ valid C ∧ t i = profile C (decode (x i)) ∧
      (a i, b i) = values C (decode (x i)) (unflat C.m C.m (s i))) := by
  have hd : 0 < size C := Nat.add_pos_left C.positiveDim _
  have h₁ : Test C.S (fun i ↦ decode (x i) ∈ valid C) :=
    hx.mem hn hd (show C.S.DefSet {u | decode u ∈ valid C} from valid_test C)
  have h₂ := scalar (profile_def C).1 hn hd hx ht
  have h₃ := Test.all _ (fun j : Fin C.m ↦
    row_test C hn hx hs (ha j) (EuclideanSpace.single j 1) 0)
  have h₄ := Test.all _ (fun j : Fin C.k ↦
    row_test C hn hx hs (hb j) 0 (EuclideanSpace.single j 1))
  apply iff_test (h₁.conj (h₂.conj (h₃.conj h₄)))
  intro i
  constructor
  · rintro ⟨h,⟨_,hf⟩,hu,hv⟩
    exact ⟨h,hf,Prod.ext (PiLp.ext fun j ↦ (hu j).2.2) (PiLp.ext fun j ↦ (hv j).2.2)⟩
  · rintro ⟨h,hf,he⟩
    have hi : x i ∈ profileDomain C := ⟨h.1.1,h.2⟩
    exact ⟨h,⟨hi,hf⟩,fun j ↦ ⟨hi,h.1.2.1,congrArg
      (fun p : Point C.m × Point C.k ↦ p.1 j) he⟩,fun j ↦ ⟨hi,h.1.2.1,congrArg
      (fun p : Point C.m × Point C.k ↦ p.2 j) he⟩⟩

#print axioms values
#print axioms values_test

end DefinableGradient.NormalChart.ProfileJet
