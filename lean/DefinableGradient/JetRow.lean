module

public import DefinableGradient.JetCramer

/-! # Computing the row of the parameter differential -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ProfileJet
open Matrix OMinimal Formula Minimum WithLp

variable (C : Disk)

/-- Lemma 3.15(ii) (lem:disk-jet, eq:disk:parameter-row). Evaluate the
displayed row in Euclidean coordinates with J = D𝓡, B = (Dᵤ𝓡)⁻¹ and
g the gradient of the profile. -/
def evaluate (p : Point C.m) (S : Mat C.m) (J : Matrix (Fin C.m) (Fin (size C)) ℝ)
    (B : Mat C.m) (g : Point (size C)) (c : Point C.m) (Z : Point C.k) : ℝ :=
  let t := ⟪p,c⟫
  let s := toEuclideanLin S c
  let w := jetVector (c, t, s, Z, (0 : Point C.m))
  let b := -toEuclideanLin B (toEuclideanLin J w)
  ⟪g, jetVector (c, t, s, Z, b)⟫

/-- Lemma 3.15(ii) (lem:disk-jet), the scalar pairing in both rows. -/
theorem inner_term {n m : ℕ} {p q : Point n → Point m} (hp : Tuple p) (hq : Tuple q) :
    Term (fun x ↦ ⟪p x,q x⟫) := by
  simp only [PiLp.inner_apply,Real.inner_apply]
  exact Term.sum (p := fun i x ↦ p x i * q x i) (fun i ↦ (hp i).mul (hq i))

/-- Lemma 3.15(ii) (lem:disk-jet), the row computation after the
inverse has been encoded uses only polynomial operations. -/
theorem row_term {n : ℕ} {p : Point n → Point C.m} {s b : Point n → Point (C.m * C.m)}
    {j : Point n → Point (C.m * size C)} {g : Point n → Point (size C)}
    (hp : Tuple p) (hs : Tuple s) (hj : Tuple j) (hb : Tuple b) (hg : Tuple g)
    (c : Point C.m) (Z : Point C.k) :
    Term (fun x ↦ evaluate C (p x) (unflat C.m C.m (s x)) (unflat C.m (size C) (j x))
      (unflat C.m C.m (b x)) (g x) c Z) := by
  have hc : Tuple (fun _ : Point n ↦ c) := fun i ↦ Formula.const (c i)
  have hZ : Tuple (fun _ : Point n ↦ Z) := fun i ↦ Formula.const (Z i)
  have h₀ : Tuple (fun _ : Point n ↦ (0 : Point C.m)) := fun _ ↦ Formula.const 0
  have ht := inner_term hp hc
  have hS := action_terms (a := C.m) (b := C.m) hs hc
  have hw := hc.cat (ht.single.cat (hS.cat (hZ.cat h₀)))
  have hJ := action_terms (a := C.m) (b := size C) hj hw
  have hB := h₀.sub (action_terms (a := C.m) (b := C.m) hb hJ)
  simp only [zero_sub] at hB
  exact inner_term hg (hc.cat (ht.single.cat (hS.cat (hZ.cat hB))))

/-- Lemma 3.15(ii) (lem:disk-jet), the encoded scalar is the value
of Df Q on the specified direction for any S. -/
theorem evaluate_eq {x} (hx : x ∈ profileDomain C) (S : Mat C.m) (c : Point C.m) (Z : Point C.k) :
    evaluate C (decode x).2.2.1 S (differential C x) (C.Du (decode x))⁻¹
      (gradient (profile C ∘ coordinates C.m C.k.val) x) c Z =
      fderiv ℝ (profile C) (decode x) (C.row (decode x) S c Z) := by
  unfold evaluate
  dsimp only
  rw [differential_apply C (show x ∈ domain C from hx.1),profile_apply C hx]
  rfl

#print axioms evaluate
#print axioms inner_term
#print axioms row_term
#print axioms evaluate_eq

end DefinableGradient.NormalChart.ProfileJet
