module

public import DefinableGradient.LevelChoiceFixed

/-! # The joint coordinates of the level minimization -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.Choice
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Level)

/-- Lemma 3.21 (lem:level-choice), inverse to the ordered pair (y,E). -/
def readPair {m : ℕ} (x : Point (m + 1)) : Point m × ℝ :=
  (fstCoord m 1 x,last m 1 x 0)

/-- Lemma 3.21 (lem:level-choice), decoding after encoding. -/
theorem read_pair {m : ℕ} (z : Point m × ℝ) : readPair (Cap.pair z) = z := by
  rw [readPair,Cap.pair,fstCoord_concat,last_concat]
  rfl

/-- Lemma 3.21 (lem:level-choice), encoding after decoding. -/
theorem pair_read {m : ℕ} (x : Point (m + 1)) : Cap.pair (readPair x) = x := by
  have h (w : Point 1) : singletonCoord (w 0) = w := by
    ext i
    exact congrArg (fun j ↦ w j) (Subsingleton.elim 0 i)
  simp only [readPair,Cap.pair,h,split_coords]

/-- Lemma 3.21 (lem:level-choice), the Euclidean coordinate order
u, b, c for the fixed-level closure and the lexicographic comparison. -/
def coordinates (m k : ℕ) : Point (k + (m + k)) ≃L[ℝ] Point k × Point m × Point k :=
  (unpack k (m + k)).trans ((ContinuousLinearEquiv.refl ℝ (Point k)).prodCongr (unpack m k))

/-- Lemma 3.21 (lem:level-choice), decoding the triple used in Minimizes. -/
theorem read_triple {m k : ℕ} (p : Point k × Point m × Point k) :
    coordinates m k (triple p) = p := (coordinates m k).apply_symm_apply p

/-- Lemma 3.21 (lem:level-choice), encoding the decoded triple. -/
theorem triple_read {m k : ℕ} (x : Point (k + (m + k))) :
    triple (coordinates m k x) = x := (coordinates m k).symm_apply_apply x

/-- Lemma 3.21 (lem:level-choice), dimension of the last three blocks. -/
abbrev size := C.k.val + (C.m.val + C.k.val)

/-- Lemma 3.21 (lem:level-choice), L in the proof, with the restriction
to K implicit in membership of the fixed-level closure. -/
def L : Set (Point (C.m.val + 1 + size C)) :=
  {x | let z := readPair (fstCoord (C.m.val + 1) (size C) x)
       z ∈ C.E ∧ coordinates C.m C.k (last (C.m.val + 1) (size C) x) ∈ C.fixed z}

/-- Lemma 3.21 (lem:level-choice), the function f on L. -/
def cost (x : Point (C.m.val + 1 + size C)) : ℝ :=
  C.F (readPair (fstCoord (C.m.val + 1) (size C) x)).1
    (coordinates C.m C.k (last (C.m.val + 1) (size C) x))

/-- Lemma 3.21 (lem:level-choice), equations on encoded arguments. -/
theorem decode (z : Point C.m × ℝ) (p : Point C.k × Point C.m × Point C.k) :
    (concatenate (Cap.pair z) (triple p) ∈ L C ↔ z ∈ C.E ∧ p ∈ C.fixed z) ∧
    cost C (concatenate (Cap.pair z) (triple p)) = C.F z.1 p := by
  simp only [L,mem_ofPred_eq,cost,fstCoord_concat,last_concat,read_pair,read_triple,and_self]

#print axioms readPair
#print axioms read_pair
#print axioms pair_read
#print axioms coordinates
#print axioms read_triple
#print axioms triple_read
#print axioms size
#print axioms L
#print axioms cost
#print axioms decode

end DefinableGradient.Levels.Choice
