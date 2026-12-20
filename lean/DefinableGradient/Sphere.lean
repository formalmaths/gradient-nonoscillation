module

public import DefinableGradient.Excursions
public import DefinableGradient.ZeroSet
import Mathlib.Tactic.Module

/-! # Polar coordinates, the comparison theorem and the exterior contradiction -/

@[expose] public section
noncomputable section
open Set
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace DefinableGradient.Polar
open Excursions NormalChart Time Blocks
variable (C : Excursions.Data)

/-- Setting 4.6 (set:sphere), projection onto the orthogonal complement of z
for unit z. This is the prescribed matrix applied to w. -/
def project {k : ℕ} (z w : Point k) := w - ⟪z, w⟫ • z

/-- Setting 4.6 (set:sphere), the open set with radial coordinate below 1. -/
def smallDomain := {y ∈ C.polarDomain | y (Fin.last C.m) < 1}

/-- Setting 4.6 (set:sphere), pull back Ω under Φ with the required chart domain. -/
def disk := {p : Point (C.m + 1) × Point C.k | p.1 ∈ C.polarDomain ∧
    (OMinimal.fstCoord C.m 1 p.1, p.1 (Fin.last C.m) • p.2) ∈ C.T ∩ C.Φ ⁻¹' C.Ω}

/-- Setting 4.6 (set:sphere), restriction to the unit sphere. -/
def sphere := {p ∈ disk C | ‖p.2‖ = 1}

/-- Setting 4.6 (set:sphere), chart maps. The diagonal matrix is specified on
vectors. Applying DΦ to the inverse velocity is equivalent to the inverse
formula because the chart has a differentiable inverse on V. -/
structure Field where
  a : Point (C.m + 1) → ℝ
  gbar : Point (C.m + 1) → Mat (C.m + 1)
  ψ : Point (C.m + 1) → Point ((C.m + C.k.val) * C.k.val + (C.m + 1))
  f : Point (C.m + 1) × Point C.k → ℝ
  q : Point (C.m + 1) × Point C.k → Point (C.m + 1)
  p : Point (C.m + 1) × Point C.k → Point C.k
  b : Point (C.m + 1) × Point C.k → Point C.m
  v : Point (C.m + 1) × Point C.k → Point C.k
  Y : Point (C.m + 1) × Point C.k → Point (C.m + 1)
  Z : Point (C.m + 1) × Point C.k → Point C.k
  ePar : Point (C.m + 1) × Point C.k → Point (C.m + 1)
  ePerp : Point (C.m + 1) × Point C.k → Point C.k
  radius : ∀ y ∈ C.polarDomain, a y = y (Fin.last C.m)
  metric : ∀ y ∈ C.polarDomain, ∀ (w : Point C.m) (s : ℝ),
    Matrix.toEuclideanLin (gbar y) (concatenate w (singletonCoord s)) =
    concatenate (Matrix.toEuclideanLin (C.g (OMinimal.fstCoord C.m 1 y)) w) (singletonCoord s)
  packet : ∀ y ∈ C.polarDomain, ψ y = concatenate
    (flatten (C.N (OMinimal.fstCoord C.m 1 y))) (‖y‖ ^ ((C.β : ℝ) - 1) • y)
  potential : ∀ t ∈ disk C, f t =
    C.F (C.Φ (OMinimal.fstCoord C.m 1 t.1, a t.1 • t.2))
  gradients : ∀ t ∈ sphere C,
    q t = gradient (fun y ↦ f (y, t.2)) t.1 ∧
    p t = project t.2 (gradient (fun z ↦ f (t.1, z)) t.2)
  velocity : ∀ t ∈ sphere C,
    let x := (OMinimal.fstCoord C.m 1 t.1, a t.1 • t.2)
    fderiv ℝ C.Φ x (b t, v t) = C.X (C.Φ x)
  polar : ∀ t ∈ sphere C,
    Y t = concatenate (b t) (singletonCoord ⟪t.2, v t⟫) ∧ a t.1 • Z t = project t.2 (v t)
  errors : ∀ t ∈ sphere C,
    Y t = -(Matrix.toEuclideanLin (gbar t.1)⁻¹ (q t)) + ePar t ∧
    a t.1 • Z t = -(a t.1)⁻¹ • p t + ePerp t

/-- Lemma 4.7 (lem:sphere-field), definability on a product domain. -/
def OnProduct {m k n : ℕ} (S : OMinimal) (D : Set (Point m × Point k))
    (f : Point m × Point k → Point n) : Prop :=
  S.DefSet ((fun x ↦ concatenate (concatenate x.1 x.2) (f x)) '' D)

/-- Lemma 4.7 (lem:sphere-field). The complete six-part goal. -/
def ComparisonStatement : Prop :=
  ∀ (C : Excursions.Data) (L : Field C),
  ∃ κ : ℝ, 1 ≤ κ ∧ ∃ W ∈ C.polarFamily, W ⊆ smallDomain C ∧
    smallDomain C ∈ C.polarFamily ∧ IsOpen (disk C) ∧
    C.S.DefSet ((fun p ↦ concatenate p.1 p.2) '' disk C) ∧ ContDiffOn ℝ 1 L.f (disk C) ∧
    Bornology.IsBounded (L.f '' disk C) ∧ OnProduct C.S (disk C) (singletonCoord ∘ L.f) ∧
    ContDiffOn ℝ 2 L.a C.polarDomain ∧ (∀ y ∈ C.polarDomain, 0 < L.a y) ∧
    ContDiffOn ℝ 2 L.gbar C.polarDomain ∧ ContDiffOn ℝ 2 L.ψ C.polarDomain ∧
    Bornology.IsBounded (L.ψ '' smallDomain C) ∧ C.S.DefScalar C.polarDomain L.a ∧
    C.S.DefMatrix C.polarDomain L.gbar ∧ C.S.DefMap C.polarDomain L.ψ ∧
    OnProduct C.S (sphere C) L.Y ∧ OnProduct C.S (sphere C) L.Z ∧
    MetricValues C.polarDomain L.gbar ∧
    (∀ y ∈ C.polarDomain, max ‖L.gbar y‖ ‖(L.gbar y)⁻¹‖ ≤ C.H) ∧
    (∀ t ∈ sphere C, project t.2 (L.Z t) = L.Z t ∧ project t.2 (L.ePerp t) = L.ePerp t) ∧
    (∀ t ∈ sphere C, t.1 ∈ W →
      let s := t.1 (Fin.last C.m)
      let b := OMinimal.fstCoord C.m 1 t.1
      let χ := ‖t.1‖ ^ ((C.β : ℝ) - 1)
      ‖L.ePar t‖ + ‖L.ePerp t‖ ≤ κ * s * (‖fderiv ℝ C.N b (L.b t)‖ + χ * ‖L.Y t‖) +
        κ * s * (χ + ‖fderiv ℝ C.N b‖) * s⁻¹ * ‖L.p t‖) ∧
    (∀ ε : ℝ, 0 < ε → ∃ E ∈ C.polarFamily, E ⊆ W ∧
      ∀ t ∈ sphere C, t.1 ∈ E → ‖L.ePar t‖ + ‖L.ePerp t‖ ≤
        ε * (L.a t.1)⁻¹ * ‖L.p t‖ + κ * L.a t.1 * ‖fderiv ℝ L.ψ t.1 (L.Y t)‖) ∧
    IsOpen C.positiveTimes ∧ ContDiffOn ℝ 1 (fun t ↦ (C.Q t, C.ω t)) C.positiveTimes ∧
    MapsTo (fun t ↦ (C.Q t, C.ω t)) C.positiveTimes (sphere C) ∧
    ∀ s ∈ C.positiveTimes, C.energy s = L.f (C.Q s, C.ω s) ∧
      (deriv C.Q s, deriv C.ω s) = (L.Y (C.Q s, C.ω s), L.Z (C.Q s, C.ω s))

/-- Lemma 4.7(iii) (lem:sphere-field). The image of the sphere projection
is orthogonal to its normal vector. -/
theorem orthogonal {k : ℕ} (z v : Point k) (hz : ‖z‖ = 1) :
    ⟪z, project z v⟫ = 0 := by
  simp [project, inner_sub_right, real_inner_smul_right, hz]

/-- Lemma 4.7(iii) (lem:sphere-field), tangency of Z and the transverse error. -/
theorem tangency (L : Field C) : ∀ t ∈ sphere C,
    project t.2 (L.Z t) = L.Z t ∧ project t.2 (L.ePerp t) = L.ePerp t := by
  intro t ht
  have ha : 0 < L.a t.1 := by rw [L.radius _ ht.1.1]; exact ht.1.1.2
  have hz : ⟪t.2, L.Z t⟫ = 0 := by
    have he := congrArg (fun x ↦ ⟪t.2, x⟫) (L.polar t ht).2
    simp only [real_inner_smul_right, orthogonal _ _ ht.2] at he
    exact (mul_eq_zero.mp he).resolve_left ha.ne'
  have hp : ⟪t.2, L.p t⟫ = 0 := by
    rw [(L.gradients t ht).2, orthogonal _ _ ht.2]
  have he := congrArg (fun x ↦ ⟪t.2, x⟫) (L.errors t ht).2
  simp only [real_inner_smul_right, inner_add_right, hp, hz, mul_zero, zero_add] at he
  simp [project, hz, he.symm]

/-- Theorem 4.8 (nri:polar), the time preimage of the polar base. -/
def times (E : Set (Point (C.m + 1))) := C.positiveTimes ∩ C.Q ⁻¹' E

/-- Theorem 4.8 (nri:polar), the six simultaneous conclusions, including
the uniform quantifier over the number of itinerary pieces. -/
def OrderStatement : Prop :=
  ∀ (C : Excursions.Data) (L : Field C),
  ∃ E ∈ C.polarFamily, IsOpen E ∧ E ⊆ smallDomain C ∧
  ∃ (n q : ℕ+) (R α : ℝ) (j : Point (C.m + 1) → Point n)
    (l : Point (C.m + 1) → Point q) (w : Point (C.m + 1) × ℝ → ℝ) (W : ℝ → ℝ),
    1 ≤ R ∧ Bornology.IsBounded (j '' E) ∧ C.S.DefMap E j ∧ ContDiffOn ℝ 2 j E ∧
    Bornology.IsBounded (l '' E) ∧ C.S.DefMap E l ∧ ContDiffOn ℝ 2 l E ∧
    Bornology.IsBounded (w '' (E ×ˢ univ)) ∧ ContinuousOn w (E ×ˢ univ) ∧
    Bornology.IsBounded (W '' times C E) ∧
    (∀ τ : ℝ, 0 < τ → ∃ O ∈ C.polarFamily, O ⊆ E ∧ ∀ y ∈ O, ∀ c,
      ‖fderiv ℝ L.ψ y c‖ ≤ τ * ‖fderiv ℝ j y c‖) ∧
    (∀ y ∈ E, ∀ u v : ℝ, u ≤ v → w (y,u) ≤ w (y,v)) ∧
    (∀ t ∈ times C E, W t = w (C.Q t, C.energy t)) ∧ HasLimit C.exterior (times C E) W α ∧
    (∀ s ∈ times C E, ∀ t ∈ times C E, s ≤ t → Icc s t ⊆ times C E →
      W t - W s ≤ -(16 : ℝ)⁻¹ * (∫ b in s..t, ‖deriv C.ω b‖) +
        R * (∫ b in s..t, ‖deriv (l ∘ C.Q) b‖)) ∧
    (∀ A ∈ Blocks.Part (univ : Set (Point (dim C.m C.k))), A.Finite → 0 < A.ncard →
      (∀ a ∈ A, C.S.DefSet a) → ∃ p : ℕ+, ∀ ε : ℝ, 0 < ε →
      ∃ B ∈ C.exterior, B ⊆ times C E ∧ ∀ s ∈ B, ∀ t ∈ B, s ≤ t → Icc s t ⊆ B →
        Icc s t ∈ PieceBlocks (d := dim C.m C.k) C.J C.x A p ∧
          (∫ b in s..t, ‖deriv C.ω b‖) < ε) ∧
    C.accessed ≠ ∅ ∧ 1 ≤ C.m

/-- Proposition 6.8 (prop:return), before combining it with Theorem 4.8. -/
def ExclusionStatement : Prop := ∀ (C : Excursions.Data) (_ : Field C), C.accessed = ∅

/-- Theorem 2.22 (nri:block), contradiction between Theorem 4.8(vi) and
Proposition 6.8. `block_original` supplies both results and constructs the field. -/
theorem no_field_of_order_and_exclusion (ho : OrderStatement) (he : ExclusionStatement)
    (C : Excursions.Data) (L : Field C) : False := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hne, _⟩ := ho C L
  exact hne (he C L)

#print axioms orthogonal
#print axioms tangency
#print axioms no_field_of_order_and_exclusion

end DefinableGradient.Polar
