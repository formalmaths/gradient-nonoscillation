module

public import DefinableGradient.LiftBallLine

/-! # Signed upper entries and the numerical growth constant -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Sample
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace
variable (C : DataLift) {b c : Point C.m} {y z v : Point (C.m + 1)}
    {Y : Mat (C.m + 1)} {i : Fin C.q}
    {U S : Set (Point C.m)}
    {E : Point C.m → Mat (C.m + 1)} {l : Fin C.m} {i' j : Fin (C.m + 1)}

/-- Lemma 4.11 (nri:pk:lift, before eq:lift-transition-derivative).
The finite index set 𝓘, with true encoding +1 and false encoding −1. -/
abbrev Index := Fin C.m × {ij : Fin (C.m + 1) × Fin (C.m + 1) // ij.1 ≤ ij.2} × Bool

/-- Lemma 4.11 (nri:pk:lift). Nonemptiness uses the positive base dimension. -/
theorem indices : (Finset.univ : Finset (Index C)).Nonempty :=
  ⟨(⟨0,C.positiveDim⟩,⟨(0,0),le_rfl⟩,true),Finset.mem_univ _⟩

/-- Lemma 4.11 (nri:pk:lift). The two signs used in the maximum. -/
def polarity (s : Bool) : ℝ := if s then 1 else -1

/-- Lemma 4.11 (nri:pk:lift). Each signed entry uses R^(i−j),
written as division by the nonnegative integral power R^(j−i). -/
def score (E : Point C.m → Mat (C.m + 1)) (ν : Index C) (b : Point C.m) :=
  let i := ν.2.1.val.1
  let j := ν.2.1.val.2
  polarity ν.2.2 * delta C E ν.1 b i j / scale C ^ (j.val - i.val)

/-- Lemma 4.11 (nri:pk:lift). The scalar maximum α. -/
def alpha (E : Point C.m → Mat (C.m + 1)) (b : Point C.m) :=
  Finset.univ.sup' (indices C) (fun ν ↦ score C E ν b)

/-- Lemma 4.11 (nri:pk:lift). The large signed-entry set 𝓑ν. -/
def large (U : Set (Point C.m)) (E : Point C.m → Mat (C.m + 1)) (ν : Index C) :=
  {b ∈ U | score C E ν b = alpha C E b ∧ scale C < alpha C E b}

/-- Lemma 4.11 (nri:pk:lift, eq:lift-growth). Bounds on the constants,
including the strict numerical growth comparison. -/
theorem constants :
    0 < mu C ∧ 1 ≤ scale C ∧
    2 * mu C < (1/2) * scale C * ((mu C)⁻¹ - (C.m + 1 : ℝ) * mu C / scale C) := by
  have hm : 1 ≤ (C.m : ℝ) := by exact_mod_cast C.positiveDim
  have hp : 2 ≤ (C.m + 1 : ℝ) := by linarith
  have hμ : 1 ≤ mu C := by unfold mu; linarith
  have hμ' := zero_lt_one.trans_le hμ
  have hR : 1 ≤ scale C := by
    unfold scale
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hμ)
  refine ⟨hμ',hR,?_⟩
  have hR' := zero_lt_one.trans_le hR
  calc
    _ < 3/2 * (C.m + 1 : ℝ) * mu C := by nlinarith
    _ = _ := by
      rw [mul_sub,mul_assoc (1 / 2) (scale C) (_ / _),mul_div_cancel₀ _ hR'.ne']
      unfold scale
      field_simp
      ring

/-- Lemma 4.11 (nri:pk:lift, eq:lift-growth). Both signs occur in
the maximum, so it bounds the absolute value of every upper entry. -/
theorem entry_le (E : Point C.m → Mat (C.m + 1)) (l : Fin C.m) (b : Point C.m)
    {i j : Fin (C.m + 1)} (hij : i ≤ j) :
    |delta C E l b i j| ≤ scale C ^ (j.val - i.val) * alpha C E b := by
  have hr := zero_lt_one.trans_le (constants C).2.1
  have h (s : Bool) : score C E (l,⟨(i,j),hij⟩,s) b ≤ alpha C E b :=
    Finset.le_sup' (fun ν ↦ score C E ν b) (Finset.mem_univ _)
  have hs : 0 < scale C ^ (j.val - i.val) := by positivity
  rw [mul_comm,abs_le]
  constructor
  · rw [neg_le,← div_le_iff₀ hs]
    simpa [score,polarity] using h false
  rw [← div_le_iff₀ hs]
  simpa [score,polarity] using h true

#print axioms Index
#print axioms indices
#print axioms polarity
#print axioms score
#print axioms alpha
#print axioms large
#print axioms constants
#print axioms entry_le

end DefinableGradient.Lift.Sample
