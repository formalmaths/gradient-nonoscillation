module

public import DefinableGradient.AnnulusOriginal
public import Mathlib.Analysis.InnerProductSpace.Orientation

/-! # Weighted scalar observations and determinant samples -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Sample
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace
variable (C : DataLift) {b c : Point C.m} {y z v : Point (C.m + 1)}
    {Y : Mat (C.m + 1)} {i : Fin C.q}

/-- Lemma 4.11 (nri:pk:lift). Horizontal inclusion ι(c)=(c,0). -/
def horizontal {m : ℕ} : Point m →L[ℝ] Point (m + 1) :=
  (unpack m 1).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)

/-- Lemma 4.11 (nri:pk:lift). The linear map taking (c,λ) to ι(c)+λz. -/
def direction {m : ℕ} (z : Point (m + 1)) : Point (m + 1) →L[ℝ] Point (m + 1) :=
  let B := (ContinuousLinearMap.fst ℝ _ _).comp (unpack m 1).toContinuousLinearMap
  let R : Point (m + 1) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last m)
  horizontal.comp B + R.smulRight z

/-- Lemma 4.11 (nri:pk:lift). The scaled displacement ξ. -/
def displacement (b : Point C.m) (z : Point (C.m + 1)) :=
  (C.a b)⁻¹ • (z - horizontal b)

/-- Lemma 4.11 (nri:pk:lift). The row Aᵢ,z as a functional. -/
def functional (i : Fin C.q) (z : Point (C.m + 1)) :=
  (dObs C.f i z).comp (direction z)

/-- Lemma 4.11 (nri:pk:lift, eq:lift-weight). The positive weight. -/
def weight (b : Point C.m) (i : Fin C.q) (z : Point (C.m + 1)) : ℝ :=
  ((1 + ‖displacement C b z‖^2)^2)⁻¹ / (1 + C.a b * ‖dObs C.f i z‖)

/-- Lemma 4.11 (nri:pk:lift). The weighted row as a Euclidean vector. -/
def weighted (b : Point C.m) (i : Fin C.q) (z : Point (C.m + 1)) :=
  weight C b i z • (toDual ℝ _).symm (functional C i z)

/-- Lemma 4.11 (nri:pk:lift). The entire set of rows at b. -/
def rows (b : Point C.m) : Set (Point (C.m + 1)) :=
  {r | ∃ i, ∃ z ∈ C.O, r = weighted C b i z}

/-- Lemma 4.11 (nri:pk:lift). The matrices with rows in the prescribed set. -/
def matrices (b : Point C.m) : Set (Mat (C.m + 1)) :=
  {Y | ∀ j, toLp 2 (Y j) ∈ rows C b}

/-- Lemma 4.11 (nri:pk:lift, eq:lift-select). The determinant supremum. -/
def maximumDet (b : Point C.m) :=
  sSup ((fun Y ↦ |Y.det|) '' matrices C b)

/-- Lemma 4.11 (nri:pk:lift, eq:lift-norm). The supremum of the
absolute evaluations of the rows. -/
def gauge (b : Point C.m) (v : Point (C.m + 1)) :=
  sSup ((fun r ↦ |⟪r,v⟫|) '' rows C b)

#print axioms horizontal
#print axioms direction
#print axioms displacement
#print axioms functional
#print axioms weight
#print axioms weighted
#print axioms rows
#print axioms matrices
#print axioms maximumDet
#print axioms gauge

end DefinableGradient.Lift.Sample
