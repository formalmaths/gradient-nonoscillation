module

public import DefinableGradient.Excursions
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Annulus transfer, lifted observations and comparison rows -/

@[expose] public section
noncomputable section
open Set WithLp
open scoped Matrix.Norms.L2Operator InnerProductSpace
namespace DefinableGradient.Lift
open NormalChart Time Excursions

variable {m q : ℕ}

/-- Lemma 4.9 (lem:annulus-transfer). Append the scalar coordinate. -/
def pair (b : Point m) (s : ℝ) := concatenate b (singletonCoord s)

/-- Lemma 4.9 (lem:annulus-transfer). The base projection. -/
def base (y : Point (m + 1)) := OMinimal.fstCoord m 1 y

/-- Lemma 4.9 (lem:annulus-transfer). The scalar projection. -/
def last (y : Point (m + 1)) := y (Fin.last m)

/-- Lemma 4.9 (lem:annulus-transfer). Product with a radial interval. -/
def cylinder (A : Set (Point m)) (I : Set ℝ) :=
  {y : Point (m + 1) | base y ∈ A ∧ last y ∈ I}

/-- Lemma 4.9 (lem:annulus-transfer), equation annulus-input. The matrix
made by adjoining the columns of the normal frame to the derivative. -/
def frame (C : Data) (b : Point C.m) : Mat (dim C.m C.k) :=
  fun i ↦ Fin.append (jacobian C.P b i) (C.N b i)

/-- Lemma 4.9 (lem:annulus-transfer), length before adjoining the last scalar.
The summands are in the order of the observations. -/
def length (C : Data) (q : ℕ) : ℕ :=
  (C.m + 1) + (dim C.m C.k).val * (dim C.m C.k).val + (C.m + 1) + q

/-- Lemma 4.9 (lem:annulus-transfer), equation annulus-list. -/
def list (C : Data) (j : Point (C.m + 1) → Point q) (a : Point C.m → ℝ)
    (y : Point (C.m + 1)) : Point (length C q + 1) :=
  let χ := ‖y‖ ^ ((C.β : ℝ) - 1)
  let φ := concatenate (concatenate (concatenate y (flatten (frame C (base y)))) (χ • y)) (j y)
  pair φ (last y / Real.sqrt ((last y)^2 + (a (base y))^2))

/-- Lemma 4.9 (lem:annulus-transfer), the derivative of a scalar observation. -/
def dObs (f : Point m → Point q) (i : Fin q) := fderiv ℝ (fun y ↦ f y i)

/-- Lemma 4.9 (lem:annulus-transfer). All six conclusions and the choice
of a late annulus, domain and observation map. -/
def AnnulusStatement : Prop :=
  ∀ (C : Data), ∀ D ∈ C.exterior, ∀ E ∈ C.polarFamily, ∀ q : ℕ+,
  ∀ O ∈ C.polarFamily, IsOpen O → ∀ j : Point (C.m + 1) → Point q,
    ContDiffOn ℝ 1 j O → Bornology.IsBounded (j '' O) → C.S.DefMap O j →
    ∃ a ∈ C.accessed, ∃ G ∈ C.𝓓, ∃ W ∈ C.baseFamily, ∃ A ∈ C.baseFamily,
    ∃ Y : Set (Point (C.m + 1)), ∃ f : Point (C.m + 1) → Point (length C q + 1),
    IsOpen W ∧ IsOpen A ∧ Bornology.IsBounded Y ∧ IsOpen Y ∧ C.S.DefSet Y ∧
    Y ⊆ O ∩ cylinder A (Ioo 0 1) ∧ Bornology.IsBounded (f '' Y) ∧ C.S.DefMap Y f ∧
    ContDiffOn ℝ 1 f Y ∧ W ⊆ A ∧ G ⊆ C.𝓙 ∩ C.B ⁻¹' W ∧ ContDiffOn ℝ 3 a A ∧
    (G ∩ C.cut a (1 / 8) ⊆ D ∧ Recurrent C.J C.𝓓 (C.J \ C.cut a (1 / 16))) ∧
    (HasLimit C.𝓓 C.𝓙 (a ∘ C.B) 0 ∧ Clearance C.S C.𝓓 C.𝓙 C.B (a ∘ C.B)) ∧
    (∀ b ∈ W, ∀ v ∈ Icc (3 / 5 : ℝ) (9 / 10), pair b (v * a b) ∈ E ∩ Y) ∧
    (∀ y ∈ Y, f y = list C j a y) ∧
    (∀ b ∈ W, ∀ v ∈ Icc (3 / 5 : ℝ) (9 / 10), ∀ i,
      a b * ‖dObs f i (pair b (v * a b))‖ ≤ 1) ∧
    (∀ u : Point (C.m + 1) → ℝ, ContDiffOn ℝ 1 u Y →
      (∀ y ∈ Y, u y = (a (base y))⁻¹ * last y) → ∀ y ∈ Y,
      fderiv ℝ u y = (1 + (u y)^2) ^ (3 / 2 : ℝ) • dObs f (Fin.last _) y)

/-- Setting 4.10 (set:lift), with p = m+1 and each index ranging in Fin.
The scalar function u and the map of matrices are restricted to the
product of the base with the positive half-line. -/
structure DataLift extends Width where
  q : ℕ+
  leQ : m + 1 ≤ q.val
  W : Set (Point m)
  window : W ∈ toWidth.family ∧ IsOpen W
  u : Point (m + 1) → ℝ
  ratio : ∀ y ∈ cylinder U (Ioi 0), u y = (a (Lift.base y))⁻¹ * last y
  annulus : Set (Point (m + 1))
  annulus_eq : annulus = cylinder W (Ioi 0) ∩ u ⁻¹' Icc (3 / 5) (9 / 10)
  O : Set (Point (m + 1))
  obsDomain : O ⊆ cylinder U (Ioi 0) ∧ Bornology.IsBounded O ∧ IsOpen O ∧ S.DefSet O ∧ annulus ⊆ O
  f : Point (m + 1) → Point q
  obs : ContDiffOn ℝ 1 f O ∧ Bornology.IsBounded (f '' O) ∧ S.DefMap O f
  coordsFirst : ∀ y ∈ O, ∀ i : Fin (m + 1), f y (Fin.castLE leQ i) = y i
  controlled : ∀ y ∈ annulus, ∀ i, a (Lift.base y) * ‖dObs f i y‖ ≤ 1
  proj : Point (m + 1) → Mat (m + 1)
  action : ∀ y ∈ cylinder U (Ioi 0), ∀ (c : Point m) (r : ℝ),
    Matrix.toEuclideanLin (proj y) (pair c r) = pair (last y • c - r • Lift.base y) r

/-- Setting 4.10 (set:lift), the constant κ. -/
def DataLift.κ (C : DataLift) := 16 * Real.sqrt (C.m + 1 : ℝ)

/-- Setting 4.10 (set:lift), the jet constant K. -/
def DataLift.K (C : DataLift) : ℝ :=
  let p := C.m + 1
  (p : ℝ) * (4 * p * (400 * (p : ℝ)) ^ 2) ^ p

#print axioms pair
#print axioms base
#print axioms last
#print axioms cylinder
#print axioms frame
#print axioms length
#print axioms list
#print axioms dObs
#print axioms AnnulusStatement
#print axioms DataLift
#print axioms DataLift.κ
#print axioms DataLift.K

/-- Lemma 4.11(i) (nri:pk:lift), common jet estimate in Lemmas 4.11 and 4.12. -/
def Jet (C : DataLift) (G : Set (Point C.m)) (E : Point C.m → Mat (C.m + 1))
    (L : Point (C.m + 1) → Mat (C.m + 1)) : Prop :=
  ∀ y ∈ C.annulus, base y ∈ G → ∀ l : Fin C.m,
    ‖L y‖ ≤ C.κ ∧ C.a (base y) *
      ‖fderiv ℝ E (base y) (EuclideanSpace.single l 1) * (E (base y))⁻¹‖ ≤ C.K

/-- Lemma 4.11(ii) (nri:pk:lift), the comparison with each scalar observation. -/
def Cover (C : DataLift) (G : Set (Point C.m))
    (L : Point (C.m + 1) → Mat (C.m + 1)) : Prop :=
  ∀ y ∈ C.annulus, base y ∈ G → ∀ (v : Point (C.m + 1)) (i : Fin C.q),
    last y * |dObs C.f i y v| ≤ C.κ * ‖Matrix.toEuclideanLin (L y) v‖

/-- Lemma 4.11 (nri:pk:lift), the choice of the triangular frame, lifted
matrix and bounded observations Z, with the three estimates. -/
def LiftStatement : Prop :=
  ∀ C : DataLift, ∃ G ∈ C.family, IsOpen G ∧
    ∃ E : Point C.m → Mat (C.m + 1),
    ∃ L : Point (C.m + 1) → Mat (C.m + 1),
    ∃ Z : Point C.m → Point ((C.m + 1) * (C.m + 1 + 1)),
    let R := cylinder G (Ioi 0)
    ContDiffOn ℝ 1 E G ∧ C.S.DefMap G (flatten ∘ E) ∧
    ContDiffOn ℝ 1 L R ∧ C.S.DefMatrix R L ∧
    ContDiffOn ℝ 1 Z G ∧ Bornology.IsBounded (Z '' G) ∧ C.S.DefMap G Z ∧ G ⊆ C.W ∧
    (∀ b ∈ G, 0 < (E b).det) ∧
    (∀ b ∈ G, ∀ i j, 0 < E b i i ∧ (j < i → E b i j = 0)) ∧
    (∀ y ∈ R, L y = E (base y) * C.proj y) ∧
    Jet C G E L ∧ Cover C G L ∧
    (∀ y ∈ C.annulus, base y ∈ G → ∀ v : Point (C.m + 1),
      ‖Matrix.toEuclideanLin (L y) v‖ ≤ C.κ * last y *
        (‖fderiv ℝ Z (base y) (base v)‖ + |fderiv ℝ C.u y v|))

/-- Lemma 4.12 (nri:rows), evaluate one comparison row on a vector. -/
def row (L : Point m → Mat m) (i : Fin m) (y z : Point m) : ℝ :=
  Matrix.toEuclideanLin (L y) z i

/-- Lemma 4.12 (nri:rows), the Christoffel correction in the base
coordinates from equation lift-christoffel, tested on the standard basis. -/
def correction (g : Point m → Mat m) (b w c : Point m) : Point m :=
  let d := fderiv ℝ g b
  let h : Point m := toLp 2 (fun i ↦
    (Matrix.toEuclideanLin (d w) c i + Matrix.toEuclideanLin (d c) w i -
      ⟪w, Matrix.toEuclideanLin (d (EuclideanSpace.single i 1)) c⟫_ℝ) / 2)
  Matrix.toEuclideanLin (g b)⁻¹ h

/-- Lemma 4.12 (nri:rows). Evaluate the dual covariant derivative on z
using the product metric and the Koszul formula. -/
def dual (C : DataLift) (L : Point (C.m + 1) → Mat (C.m + 1)) (i : Fin (C.m + 1))
    (y v z : Point (C.m + 1)) : ℝ :=
  fderiv ℝ (fun x ↦ row L i x v) y z -
    row L i y (pair (correction C.g (base y) (base z) (base v)) 0)

/-- Lemma 4.12 (nri:rows), the comparison constant in nri:stable. -/
def rowConstant (C : DataLift) (Λ : ℝ) : ℝ :=
  let p : ℝ := C.m + 1
  let d : ℝ := (dim C.m C.k).val
  Real.sqrt (p * Λ) * (1 + Real.sqrt C.m * C.K + Λ^4 * C.κ^2 *
    (Real.sqrt (d * C.m) + 3 * Real.sqrt p / (C.β : ℝ)))

/-- Lemma 4.12 (nri:rows), both comparison row estimates. The block
metric on the left of the unit bound is evaluated as a quadratic form. -/
def RowsStatement : Prop :=
  ∀ C : DataLift, ∀ Λ : ℝ, 1 ≤ Λ →
    (∀ b ∈ C.W, max ‖fderiv ℝ C.P b‖ (max ‖C.M (C.P b)‖ ‖(C.g b)⁻¹‖) ≤ Λ ∧
      ‖fderiv ℝ (C.M ∘ C.P) b‖ ≤ Λ * ‖b‖ ^ ((C.β : ℝ) - 1)) →
    ∀ (σ : Fin (dim C.m C.k) → Fin C.m → Fin C.q) (τ : Fin (C.m + 1) → Fin C.q),
    (∀ y ∈ C.O, ∀ i l j, C.f y (σ i l) = jacobian C.P (base y) i l ∧
      C.f y (τ j) = (‖y‖ ^ ((C.β : ℝ) - 1) • y : Point (C.m + 1)) j) →
    ∀ G ∈ C.family, IsOpen G → G ⊆ C.W →
    ∀ E : Point C.m → Mat (C.m + 1), ContDiffOn ℝ 1 E G → (∀ b ∈ G, 0 < (E b).det) →
    ∀ L : Point (C.m + 1) → Mat (C.m + 1),
    (∀ y ∈ cylinder G (Ioi 0), L y = E (base y) * C.proj y) →
    Jet C G E L → Cover C G L →
    ∃ G' ∈ C.family, IsOpen G' ∧ G' ⊆ G ∧
    ∀ y ∈ C.annulus, base y ∈ G' → ∀ (v z : Point (C.m + 1)) (j : Fin (C.m + 1)),
    ⟪base z, Matrix.toEuclideanLin (C.g (base y)) (base z)⟫_ℝ + (last z)^2 ≤ 1 →
    |row L j y z| ≤ Real.sqrt Λ * C.κ ∧
    |last y * dual C L j y v z + last v * row L j y z| ≤
      rowConstant C Λ * sSup (Set.range (fun i ↦ |row L i y v|))

#print axioms Jet
#print axioms Cover
#print axioms LiftStatement
#print axioms row
#print axioms correction
#print axioms dual
#print axioms rowConstant
#print axioms RowsStatement

/-- Lemma 4.9(vi) (lem:annulus-transfer), derivative of the last scalar
observation expressed as a function of the ratio. -/
theorem ratio_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * (1 + t^2) ^ (-(1 / 2) : ℝ))
      ((1 + x^2) ^ (3 / 2 : ℝ))⁻¹ x := by
  have hp : 0 < 1 + x^2 := by positivity
  have hd : HasDerivAt (fun t : ℝ ↦ 1 + t^2) (2*x) x := by
    simpa only [pow_two, one_mul, mul_one, two_mul, Pi.mul_apply] using
      ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).const_add 1
  have h := (hasDerivAt_id' x).mul
    (hd.rpow_const (p := -(1 / 2)) (Or.inl (ne_of_gt hp)))
  convert h using 1
  have hpow : (1 + x^2) ^ (-(1 / 2) : ℝ) =
      (1 + x^2) * (1 + x^2) ^ (-(3 / 2) : ℝ) := by
    rw [show (-(1 / 2) : ℝ) = 1 + -(3 / 2) by norm_num, Real.rpow_add hp, Real.rpow_one]
  rw [hpow, show (-(1 / 2) - 1 : ℝ) = -(3 / 2) by norm_num, Real.rpow_neg hp.le]
  ring

/-- Lemma 4.9(iv) (lem:annulus-transfer), the last coordinate in equation
annulus-list agrees with the normalized ratio on a positive width. -/
theorem last_eq_ratio (s a : ℝ) (ha : 0 < a) :
    s / Real.sqrt (s^2 + a^2) =
    (a⁻¹ * s) * (1 + (a⁻¹ * s)^2) ^ (-(1 / 2) : ℝ) := by
  have he : s^2 + a^2 = a^2 * (1 + (a⁻¹ * s)^2) := by
    field_simp
    ring
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le,
    Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  rw [div_eq_mul_inv, mul_inv]
  ring

/-- Lemma 4.9(vi) (lem:annulus-transfer), the full division identity from
the list and positivity on the chosen open set. -/
theorem division (C : Data) (j : Point (C.m + 1) → Point q) (a : Point C.m → ℝ)
    {Y : Set (Point (C.m + 1))} (hY : IsOpen Y) (ha : ∀ y ∈ Y, 0 < a (base y))
    (f : Point (C.m + 1) → Point (length C q + 1)) (hf : ∀ y ∈ Y, f y = list C j a y)
    (u : Point (C.m + 1) → ℝ) (hu : ContDiffOn ℝ 1 u Y)
    (he : ∀ y ∈ Y, u y = (a (base y))⁻¹ * last y) (y : Point (C.m + 1)) (hy : y ∈ Y) :
    fderiv ℝ u y = (1 + (u y)^2) ^ (3 / 2 : ℝ) • dObs f (Fin.last _) y := by
  have hd := ((hu.differentiableOn one_ne_zero) y hy).differentiableAt (hY.mem_nhds hy)
  have h := (ratio_deriv (u y)).comp_hasFDerivAt y hd.hasFDerivAt
  have hder : dObs f (Fin.last _) y = ((1 + (u y)^2) ^ (3 / 2 : ℝ))⁻¹ • fderiv ℝ u y := by
    apply HasFDerivAt.fderiv
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hY.mem_nhds hy] with z hz
    simp only [Function.comp_apply, hf z hz, he z hz]
    have hp (w : Point (length C q)) (r : ℝ) : pair w r (Fin.last _) = r := by
      change Fin.append w.ofLp (singletonCoord r).ofLp ((0 : Fin 1).natAdd _) = r
      rw [Fin.append_right]
      rfl
    exact (hp _ _).trans (last_eq_ratio _ _ (ha z hz))
  rw [hder, smul_inv_smul₀ (by positivity : (1 + (u y)^2) ^ (3 / 2 : ℝ) ≠ 0)]

/-- Lemma 4.9(v) (lem:annulus-transfer), the first scalar bounds of
equation annulus-gradient, using the test on Z and the annulus endpoints. -/
theorem input_gradient {a v t : ℝ} (ha : 0 < a) (hv : v ∈ Icc (3 / 5 : ℝ) (9 / 10))
    (ht : 0 ≤ t) (h : v * a * t < 1 / 2) : a * t ≤ 5 / 6 := by
  nlinarith [mul_le_mul_of_nonneg_right hv.1 (mul_nonneg ha.le ht)]

/-- Lemma 4.12 (nri:rows), first row estimate in nri:stable after the
spectral bound on the Euclidean norm of z. -/
theorem row_bound (C : DataLift) (G : Set (Point C.m)) (E : Point C.m → Mat (C.m + 1))
    (L : Point (C.m + 1) → Mat (C.m + 1)) (hjet : Jet C G E L)
    (y : Point (C.m + 1)) (hy : y ∈ C.annulus) (hb : base y ∈ G)
    (Λ : ℝ) (z : Point (C.m + 1)) (hz : ‖z‖ ≤ Real.sqrt Λ) (j : Fin (C.m + 1)) :
    |row L j y z| ≤ Real.sqrt Λ * C.κ := by
  have hl := (hjet y hy hb ⟨0, C.positiveDim⟩).1
  have h := (Matrix.toEuclideanLin (L y)).toContinuousLinearMap.le_opNorm z
  calc
    _ ≤ ‖Matrix.toEuclideanLin (L y) z‖ := by
      simpa only [row, Real.norm_eq_abs] using PiLp.norm_apply_le (Matrix.toEuclideanLin (L y) z) j
    _ ≤ ‖L y‖ * ‖z‖ := by rw [Matrix.l2_opNorm_def]; exact h
    _ ≤ C.κ * Real.sqrt Λ :=
      mul_le_mul hl hz (norm_nonneg _) ((norm_nonneg _).trans hl)
    _ = _ := mul_comm _ _

#print axioms ratio_deriv
#print axioms last_eq_ratio
#print axioms division
#print axioms input_gradient
#print axioms row_bound

end DefinableGradient.Lift
