module

public import DefinableGradient.FootOriginal
public import DefinableGradient.RowsPolynomial

/-! # Coordinates for the parameter family in Lemma 3.15 -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ProfileJet
open Matrix OMinimal Formula Minimum WithLp

variable {m k n : ℕ}

/-- Lemma 3.15 (lem:disk-jet), read the five Euclidean blocks used
by jetVector. -/
def decode (v : Point (m + (1 + (m + (k + m))))) : Jet m k :=
  let a := last m (1 + (m + (k + m))) v
  let b := last 1 (m + (k + m)) a
  let c := last m (k + m) b
  (fstCoord m _ v, fstCoord 1 _ a 0, fstCoord m _ b, fstCoord k _ c, last k m c)

/-- Lemma 3.15 (lem:disk-jet), the parameter list has exactly
the coordinates of its concatenation. -/
theorem decode_jet (ν : Jet m k) : decode (jetVector ν) = ν := by
  simp only [decode,jetVector,fstCoord_concat,last_concat,Prod.mk.eta]
  rfl

/-- Lemma 3.15 (lem:disk-jet), no extra constraints on the encoding. -/
theorem jet_decode (v : Point (m + (1 + (m + (k + m))))) : jetVector (decode v) = v := by
  have h (w : Point 1) : singletonCoord (w 0) = w := by
    ext i
    exact congrArg (fun j ↦ w j) (Subsingleton.elim 0 i)
  simp only [decode,jetVector,h,split_coords]

/-- Lemma 3.15 (lem:disk-jet), the linear coordinate identification
for taking derivatives on the open parameter domain. -/
def coordinates (m k : ℕ) : Point (m + (1 + (m + (k + m)))) ≃L[ℝ] Jet m k :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := decode
      invFun := jetVector
      left_inv := jet_decode
      right_inv := decode_jet
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Lemma 3.15 (lem:disk-jet), polynomial operations on the five blocks. -/
theorem blocks {v : Point n → Point (m + (1 + (m + (k + m))))} (h : Tuple v) :
    Tuple (fun x ↦ (decode (v x)).1) ∧ Term (fun x ↦ (decode (v x)).2.1) ∧
    Tuple (fun x ↦ (decode (v x)).2.2.1) ∧ Tuple (fun x ↦ (decode (v x)).2.2.2.1) ∧
    Tuple (fun x ↦ (decode (v x)).2.2.2.2) := by
  refine ⟨fun i ↦ h (i.castAdd _),h ((Fin.castAdd _ (0 : Fin 1)).natAdd m),
    fun i ↦ h (((i.castAdd _).natAdd 1).natAdd m),
    fun i ↦ h ((((i.castAdd m).natAdd m).natAdd 1).natAdd m),
    fun i ↦ h ((((i.natAdd k).natAdd m).natAdd 1).natAdd m)⟩

#print axioms decode
#print axioms decode_jet
#print axioms jet_decode
#print axioms coordinates
#print axioms blocks

end DefinableGradient.NormalChart.ProfileJet
