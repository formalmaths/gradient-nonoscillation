module

public import DefinableGradient.DiskEstimates
public import DefinableGradient.FrameWeighted

/-! # Normalized differential rows and the unbounded locus -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Rows
open OMinimal Formula Minimum

variable {m n q : ℕ} (f : Point m × Point n → Point q) (θ : Point m × Point n → ℝ)

/-- Lemma 3.10 (lem:rows), the two partial derivatives of f. -/
def horizontal (y : Point m) (z : Point n) := fderiv ℝ (fun u ↦ f (u, z)) y
def vertical (y : Point m) (z : Point n) := fderiv ℝ (fun v ↦ f (y, v)) z

/-- Lemma 3.10 (lem:rows), the normalized row Rᵢ(y, z). -/
def row (i : Fin q) (y : Point m) (z : Point n) :=
  (θ (y, z))⁻¹ • fderiv ℝ (fun u ↦ f (u, z) i) y

/-- Lemma 3.10 (lem:rows), the full row set L_y, with no compactness assumption. -/
def family (Z : Set (Point n)) (y : Point m) :=
  {r | ∃ i z, z ∈ Z ∧ r = row f θ i y z}

/-- Lemma 3.10 (lem:rows), an infinite supremum of norms means the
family of rows is unbounded. -/
def exceptional (U : Set (Point m)) (Z : Set (Point n)) :=
  {y ∈ U | ¬ Bornology.IsBounded (family f θ Z y)}

variable {f θ} {U : Set (Point m)} {Z : Set (Point n)}
  {y : Point m} {z : Point n}

/-- Lemma 3.10 (lem:rows), evaluation of a row by the chain rule. -/
theorem row_apply (hf : DifferentiableAt ℝ f (y, z)) (θ : Point m × Point n → ℝ)
    (i : Fin q) (b : Point m) :
    row f θ i y z b = (θ (y, z))⁻¹ * horizontal f y z b i := by
  have h : DifferentiableAt ℝ (fun u ↦ f (u, z)) y :=
    hf.comp y (differentiableAt_id.prodMk (differentiableAt_const _))
  exact congrArg ((θ (y, z))⁻¹ * ·) (FrameWeighted.D_coord h b i)

/-- Lemma 3.10 (lem:rows, eq:row-witness). The unbounded row supremum
is equivalent to exceeding every positive threshold with the full horizontal
derivative divided by θ. -/
theorem exceptional_iff (hy : y ∈ U) (hf : ∀ z ∈ Z, DifferentiableAt ℝ f (y, z))
    (hθ : ∀ z ∈ Z, 1 ≤ θ (y, z)) :
    y ∈ exceptional f θ U Z ↔
      ∀ B : ℝ, 0 < B → ∃ z ∈ Z, B * θ (y, z) < ‖horizontal f y z‖ := by
  constructor
  · intro he B hB
    by_contra! hh
    apply he.2
    refine isBounded_iff_forall_norm_le.mpr ⟨B,?_⟩
    rintro _ ⟨i,z,hz,rfl⟩
    have ht := zero_lt_one.trans_le (hθ z hz)
    apply ContinuousLinearMap.opNorm_le_bound _ hB.le
    intro b
    rw [row_apply (hf z hz),norm_mul,Real.norm_of_nonneg (inv_pos.mpr ht).le,
      inv_mul_le_iff₀ ht]
    refine (PiLp.norm_apply_le _ _).trans (((horizontal f y z).le_opNorm b).trans ?_)
    exact (mul_le_mul_of_nonneg_right (hh z hz) (norm_nonneg b)).trans_eq (by ring)
  intro hh
  refine ⟨hy,?_⟩
  intro hbd
  obtain ⟨K,hK⟩ := isBounded_iff_forall_norm_le.mp hbd
  let M := max K 1
  have hm : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨z,hz,hz'⟩ := hh (Real.sqrt q * M + 1) (by positivity)
  have ht := zero_lt_one.trans_le (hθ z hz)
  apply hz'.not_ge
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro b
  have h (i : Fin q) : |horizontal f y z b i| ≤ θ (y, z) * (M * ‖b‖) := by
    have hu : ‖row f θ i y z‖ ≤ M :=
      (hK _ ⟨i,z,hz,rfl⟩).trans (le_max_left _ _)
    have he := ((row f θ i y z).le_opNorm b).trans
      (mul_le_mul_of_nonneg_right hu (norm_nonneg b))
    rwa [row_apply (hf z hz),norm_mul,Real.norm_of_nonneg (inv_pos.mpr ht).le,
      Real.norm_eq_abs,inv_mul_le_iff₀ ht] at he
  refine (FrameWeighted.column_bound _ (by positivity) h).trans ?_
  nlinarith [mul_nonneg ht.le (norm_nonneg b)]

#print axioms row
#print axioms family
#print axioms exceptional
#print axioms row_apply
#print axioms exceptional_iff

end DefinableGradient.NormalChart.Rows
