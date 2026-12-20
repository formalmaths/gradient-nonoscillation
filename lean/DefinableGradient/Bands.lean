module

public import DefinableGradient.Sphere
public import DefinableGradient.Cap

/-! # Energy components and bands over a spherical cap -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace DefinableGradient.Bands
open Polar NormalChart

/-- Setting 5.1 (set:cap). The parameters of the chosen cap. -/
structure CapData where
  C : Excursions.Data
  L : Field C
  center : Point C.k
  radius : ℝ
  unit : ‖center‖ = 1
  size : radius ∈ Ioo (0 : ℝ) (1 / 4)

namespace CapData
variable (D : CapData)

/-- Setting 5.1 (set:cap), the family of all cap parameters. -/
def parameters := {p : Point D.C.k × ℝ | ‖p.1‖ = 1 ∧ p.2 ∈ Ioo (0 : ℝ) (1 / 4)}

/-- Setting 5.1 (set:cap), closed spherical cap. -/
def capAt (p : Point D.C.k × ℝ) := {z : Point D.C.k | ‖z‖ = 1 ∧ ‖z - p.1‖ ≤ p.2}

/-- Setting 5.1 (set:cap), distinguished cap. -/
def cap := D.capAt (D.center, D.radius)

/-- Setting 5.1 (set:cap), admissible directions at y. -/
def dirs (y : Point (D.C.m + 1)) := {z | (y,z) ∈ sphere D.C}

/-- Setting 5.1 (set:cap), range of energy over an arbitrary subset of the sphere. -/
def energies (A : Set (Point D.C.k)) (y : Point (D.C.m + 1)) :=
  (fun z ↦ D.L.f (y,z)) '' (A ∩ D.dirs y)

/-- Setting 5.1 (set:cap), the joint range of all caps. -/
def attained := {p : (Point D.C.k × ℝ) × Point (D.C.m + 1) × ℝ |
  p.1 ∈ D.parameters ∧ p.2.1 ∈ D.C.polarDomain ∧ p.2.2 ∈ D.energies (D.capAt p.1) p.2.1}

/-- Setting 5.1 (set:cap), closure after fixing the cap, base and energy. -/
def level (p : Point D.C.k × ℝ) (y : Point (D.C.m + 1)) (E : ℝ) :=
  closure ((fun z ↦ (z, D.L.q (y,z), (D.L.a y)⁻¹ • D.L.p (y,z))) ''
    {z ∈ D.capAt p ∩ D.dirs y | D.L.f (y,z) = E})

/-- Setting 5.1 (set:cap), the contravariant vector. -/
def vec (y : Point (D.C.m + 1)) (z : Point D.C.k) :=
  Matrix.toEuclideanLin (D.L.gbar y)⁻¹ (D.L.q (y,z))

/-- Setting 5.1 (set:cap), squared metric norm for a given pair. -/
def cost (y v : Point (D.C.m + 1)) (p : Point D.C.k) :=
  ⟪v, Matrix.toEuclideanLin (D.L.gbar y) v⟫ + (D.L.a y) ^ (-2 : ℤ) * ‖p‖ ^ 2

/-- Setting 5.1 (set:cap), the metric energy of the actual derivatives. -/
def mass (y : Point (D.C.m + 1)) (z : Point D.C.k) :=
  D.cost y (D.vec y z) (D.L.p (y,z))

end CapData

/-- Lemma 5.2 (lem:cap-components). End flags are Boolean. The separator
at index i is used when i + 1 is still an index of the family. -/
def ComponentsStatement : Prop :=
  ∀ D : CapData, ∃ O ∈ D.C.polarFamily, IsOpen O ∧ O ⊆ smallDomain D.C ∧
  ∃ (l : ℕ) (α θ : Point (D.C.m + 1) → Point l) (σ τ : Fin l → Bool)
    (I : Fin l → Point (D.C.m + 1) → Set ℝ) (γ : Fin (l - 1) → Point (D.C.m + 1) → ℝ),
    D.C.S.DefMap O α ∧ D.C.S.DefMap O θ ∧ ContinuousOn α O ∧ ContinuousOn θ O ∧
    (∀ i, ContinuousOn (γ i) O) ∧
    (∀ y ∈ O, D.energies D.cap y = ⋃ i, I i y) ∧
    (∀ y ∈ O, ∀ i, (I i y).Nonempty ∧ α y i ≤ θ y i ∧
      I i y = Ioo (α y i) (θ y i) ∪ {E | E = α y i ∧ σ i = true} ∪
        {E | E = θ y i ∧ τ i = true}) ∧
    (∀ i : Fin (l - 1), ∀ y ∈ O,
      let a : Fin l := ⟨i.val, by omega⟩
      let b : Fin l := ⟨i.val + 1, by omega⟩
      θ y a ≤ α y b ∧ γ i y = (θ y a + α y b) / 2 ∧ γ i y ∉ D.energies D.cap y) ∧
    ∀ J : Set ℝ, Convex ℝ J → J ⊆ times D.C O → J.Nonempty → MapsTo D.C.ω J D.cap →
      ∃ i, ∀ t ∈ J, D.C.energy t ∈ I i (D.C.Q t)

/-- Setting 5.5 (set:band). Compactification of a vector. -/
def compactify {n : ℕ} (u : Point n) := (Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ • u

/-- Setting 5.5 (set:band). Decoding with zero value in the infinite case. -/
def decode {n : ℕ} (u : Point n) :=
  if ‖u‖ < 1 then (Real.sqrt (1 - ‖u‖ ^ 2))⁻¹ • u else 0

/-- Setting 5.5 (set:band). Endpoints are indexed by the real numbers
0 and radius. The traces are constrained only at those indices. -/
structure Band extends CapData where
  O : Set (Point (C.m + 1))
  base : O ∈ C.polarFamily ∧ IsOpen O ∧ O ⊆ smallDomain C
  F : Point (C.m + 1) × ℝ → ℝ
  σ : Point (C.m + 1) × ℝ → Point C.k
  V : Point (C.m + 1) × ℝ → Point (C.m + 1)
  P : Point (C.m + 1) × ℝ → Point C.k
  h : Point (C.m + 1) × ℝ → Point (C.m + 1 + C.k.val)
  M : Point (C.m + 1) × ℝ → ℝ
  E : ℝ → Point (C.m + 1) → ℝ
  σEnd : ℝ → Point (C.m + 1) → Point C.k
  hEnd : ℝ → Point (C.m + 1) → Point (C.m + 1 + C.k.val)
  vEnd : ℝ → Point (C.m + 1) → Point (C.m + 1)
  pEnd : ℝ → Point (C.m + 1) → Point C.k
  mEnd : ℝ → Point (C.m + 1) → ℝ
  regular :
    let H := O ×ˢ Ioo 0 radius
    ContDiffOn ℝ 2 F H ∧ Cap.DefGraph C.S H (singletonCoord ∘ F) ∧
    ContDiffOn ℝ 2 σ H ∧ Cap.DefGraph C.S H σ ∧ MapsTo σ H toCapData.cap ∧
    ContDiffOn ℝ 2 V H ∧ Cap.DefGraph C.S H V ∧ ContDiffOn ℝ 2 P H ∧ Cap.DefGraph C.S H P
  selected : ∀ t ∈ O ×ˢ Ioo 0 radius,
    0 ≤ M t ∧ M t = toCapData.cost t.1 (V t) (P t) ∧ h t = compactify (concatenate (V t) (P t))
  ends : ∀ r ∈ ({0, radius} : Set ℝ),
    ContDiffOn ℝ 2 (E r) O ∧ C.S.DefScalar O (E r) ∧
    ContDiffOn ℝ 2 (σEnd r) O ∧ C.S.DefMap O (σEnd r) ∧ MapsTo (σEnd r) O toCapData.cap ∧
    ContDiffOn ℝ 2 (hEnd r) O ∧ C.S.DefMap O (hEnd r)
  labels : ∀ y ∈ O,
    let I := Ioo (E 0 y) (E radius y)
    E 0 y < E radius y ∧ StrictMonoOn (fun s ↦ F (y,s)) (Ioo 0 radius) ∧
    BijOn (fun s ↦ F (y,s)) (Ioo 0 radius) I ∧ I ⊆ toCapData.energies toCapData.cap y
  limit_data : ∀ t ∈ O ×ˢ Ioo 0 radius,
    (σ t, Matrix.toEuclideanLin (L.gbar t.1) (V t), (L.a t.1)⁻¹ • P t) ∈
      toCapData.level (center, radius) t.1 (F t) ∧
    ∀ z ∈ toCapData.cap ∩ toCapData.dirs t.1, L.f (t.1,z) = F t → M t ≤ toCapData.mass t.1 z
  derivatives : ∀ y ∈ O, ∀ s ∈ Ioo 0 radius,
    gradient (fun z ↦ F (z,s)) y = Matrix.toEuclideanLin (L.gbar y) (V (y,s)) +
      Matrix.toEuclideanLin (jacobian (fun z ↦ σ (z,s)) y).transpose (P (y,s)) ∧
    0 < deriv (fun t ↦ F (y,t)) s ∧
    deriv (fun t ↦ F (y,t)) s = ⟪P (y,s), deriv (fun t ↦ σ (y,t)) s⟫ ∧
    ‖deriv (fun t ↦ σ (y,t)) s‖ ≤ 2 * (C.k.val : ℝ)
  limits : ∀ y ∈ O, ∀ r ∈ ({0, radius} : Set ℝ),
    Tendsto (fun t ↦ (F t, σ t, h t)) (𝓝[O ×ˢ Ioo 0 radius] (y,r))
      (𝓝 (E r y, σEnd r y, hEnd r y)) ∧
    Tendsto (fun s ↦ ‖gradient (fun z ↦ F (z,s)) y - gradient (E r) y‖ +
      ‖fderiv ℝ (fun z ↦ σ (z,s)) y - fderiv ℝ (σEnd r) y‖) (𝓝[Ioo 0 radius] r) (𝓝 0)
  trace : ∀ r ∈ ({0, radius} : Set ℝ), ∀ y ∈ O,
    concatenate (vEnd r y) (pEnd r y) = decode (hEnd r y) ∧
    0 ≤ mEnd r y ∧ mEnd r y = toCapData.cost y (vEnd r y) (pEnd r y)

/-- Lemma 5.6 (lem:cap-limits). The infinite lower limit is convergence
to the filter atTop. All joint limits are restricted to the band. -/
def RecoveryStatement : Prop :=
  ∀ B : Band, ∀ y ∈ B.O, ∀ r ∈ ({0, B.radius} : Set ℝ),
    let H := B.O ×ˢ Ioo 0 B.radius
    (∀ u : ℕ → Point (B.C.m + 1) × ℝ, (∀ i, u i ∈ H) →
      Tendsto (fun i ↦ (u i).1) atTop (𝓝 y) →
      Tendsto (B.F ∘ u) atTop (𝓝 (B.E r y)) →
      Tendsto (fun i ↦ (u i).2) atTop (𝓝 r)) ∧
    ‖B.hEnd r y‖ ≤ 1 ∧
    (‖B.hEnd r y‖ = 1 → Tendsto B.M (𝓝[H] (y,r)) atTop) ∧
    (‖B.hEnd r y‖ < 1 →
      Tendsto (fun t ↦ (B.V t, B.P t, B.M t)) (𝓝[H] (y,r))
        (𝓝 (B.vEnd r y, B.pEnd r y, B.mEnd r y)) ∧
      gradient (B.E r) y = Matrix.toEuclideanLin (B.L.gbar y) (B.vEnd r y) +
        Matrix.toEuclideanLin (jacobian (B.σEnd r) y).transpose (B.pEnd r y))

/-- Setting 5.7 (set:cap-sections), including the possibly empty index set. -/
structure Sections extends Band where
  I : Set ℕ+
  finite : I.Finite
  α : ℕ+ → Point (C.m + 1) → ℝ
  sections : ∀ i ∈ I,
    ContDiffOn ℝ 1 (α i) O ∧ MapsTo (α i) O (Ioo 0 radius) ∧ C.S.DefScalar O (α i)

namespace Sections
variable (B : Sections)

/-- Setting 5.7 (set:cap-sections), the derivative constant. -/
def K₁ := 48 * Real.sqrt (B.C.m + 1 : ℝ)

/-- Setting 5.7 (set:cap-sections), the maximum in eq:cap-derivatives. -/
def Γ (y : Point (B.C.m + 1)) (s : ℝ) (v : Point (B.C.m + 1)) : ℝ :=
  let pr := OMinimal.fstCoord B.C.m 1
  sSup ({‖fderiv ℝ B.C.N (pr y) (pr v)‖, ‖y‖ ^ ((B.C.β : ℝ) - 1) * ‖v‖,
      ‖fderiv ℝ (fun z ↦ B.σ (z,s)) y v‖} ∪
    (fun r ↦ ‖fderiv ℝ (B.σEnd r) y v‖) '' ({0, B.radius} : Set ℝ) ∪
    (fun i ↦ |fderiv ℝ (B.α i) y v|) '' B.I)

/-- Setting 5.9 (set:cap-tests), interior energy graphs. -/
def energyGraph (i : ℕ+) (y : Point (B.C.m + 1)) := B.F (y,B.α i y)

/-- Setting 5.9 (set:cap-tests), graphs on O represented by the given extensions. -/
def graphs := B.energyGraph '' B.I ∪ B.E '' ({0,B.radius} : Set ℝ)

/-- Setting 5.9 (set:cap-tests), physical energy rate. -/
def rate (y : Point (B.C.m + 1)) (z : Point B.C.k) :=
  ⟪B.L.q (y,z), B.L.Y (y,z)⟫ + ⟪B.L.p (y,z), B.L.Z (y,z)⟫

/-- Setting 5.9 (set:cap-tests), actual directions at the graph energy. -/
def fiber (G : Point (B.C.m + 1) → ℝ) (y : Point (B.C.m + 1)) :=
  {z ∈ B.cap ∩ B.dirs y | B.L.f (y,z) = G y}

/-- Setting 5.9 (set:cap-tests), interior section tests. -/
def X (i : ℕ+) := {y ∈ B.O | ∀ z ∈ B.fiber (B.energyGraph i) y,
  B.rate y z < fderiv ℝ (B.energyGraph i) y (B.L.Y (y,z))}

/-- Setting 5.9 (set:cap-tests), infinite endpoint test. -/
def infEnd (r : ℝ) := {y ∈ B.O | ‖B.hEnd r y‖ = 1}

/-- Setting 5.9 (set:cap-tests), zero endpoint test. -/
def zeroEnd (r : ℝ) := {y ∈ B.O \ B.infEnd r | B.mEnd r y = 0}

/-- Setting 5.9 (set:cap-tests), strict endpoint crossing test. -/
def endTest (r : ℝ) := {y ∈ B.O \ B.infEnd r | ∀ z ∈ B.fiber (B.E r) y,
  B.mEnd r y ≤ B.mass y z → B.rate y z < fderiv ℝ (B.E r) y (B.L.Y (y,z))}

/-- Setting 5.9 (set:cap-tests), the complete family of tests. -/
def tests := B.X '' B.I ∪ ⋃ r ∈ ({0,B.radius} : Set ℝ), {B.infEnd r, B.zeroEnd r, B.endTest r}

end Sections

/-- Lemma 5.10 (lem:cap-tests). Decisions on one open restriction and rates. -/
def DecisionsStatement : Prop :=
  ∀ B : Sections, (∃ W ∈ B.C.polarFamily, IsOpen W ∧ W ⊆ B.O ∧
    ∀ T ∈ B.tests, W ⊆ T ∨ W ∩ T = ∅) ∧
  ∀ G ∈ B.graphs, ∀ t ∈ times B.C B.O,
    deriv B.C.energy t = B.rate (B.C.Q t) (B.C.ω t) ∧ B.rate (B.C.Q t) (B.C.ω t) ≤ 0 ∧
    deriv (G ∘ B.C.Q) t = fderiv ℝ G (B.C.Q t) (B.L.Y (B.C.Q t, B.C.ω t))

/-- Lemma 5.10 (lem:cap-tests), finiteness of the tests for the simultaneous decision. -/
theorem tests_finite (B : Sections) : B.tests.Finite := by
  apply (B.finite.image B.X).union
  exact (finite_singleton B.radius |>.insert 0).biUnion fun r _ ↦ by
    exact ((finite_singleton (B.endTest r)).insert (B.zeroEnd r)).insert (B.infEnd r)

#print axioms tests_finite

end DefinableGradient.Bands
