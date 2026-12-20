module

public import DefinableGradient.NormalChart

/-!
# A disk chart anchored at the physical boundary

Setting 3.12 (set:disk), The equations for the foot of a disk.
Setting 3.14 (set:anchored), Physical and radial coordinates.
Pairs are native products for derivatives and concatenate in order for graph tests.
-/

@[expose] public section
noncomputable section
open Set WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace DefinableGradient
namespace NormalChart

/-- Setting 3.12 (set:disk). Ambient space of (y, λ, p, z, u). -/
abbrev Jet (m k : ℕ) := Point m × ℝ × Point m × Point k × Point m

/-- Setting 3.12 (set:disk). The equations for the foot of a disk.
The five arguments are evaluated only in 𝓥. -/
structure Disk extends Width where
  K : ℝ
  hK : 1 ≤ K
  D : Set (Point k)
  disk : D = Metric.ball 0 (K + 1)
  e : Point k
  axis : ∀ i : Fin k, e i = if i.val = 0 then 1 else 0
  𝓜 : Point m → Mat (dim m k)
  frozen : EqOn 𝓜 (M ∘ P) U
  G : Point m → Mat m
  metricG : ∀ y ∈ U, G y = g y + Matrix.vecMulVec (gradient a y).ofLp (gradient a y).ofLp
  𝓥 : Set (Jet m k)
  jetDomain : 𝓥 = U ×ˢ Ioi 0 ×ˢ univ ×ˢ univ ×ˢ U
  𝓦 : Jet m k → Point (dim m k)
  Γ : Jet m k → ℝ
  𝓡 : Jet m k → Point m
  jet : ∀ y r p z u, (y, r, p, z, u) ∈ 𝓥 →
    let w := 𝓦 (y, r, p, z, u)
    w = r⁻¹ • (P u - P y) ∧
    Γ (y, r, p, z, u) = (2 : ℝ)⁻¹ * (1 - ‖z‖ ^ 2 - ⟪w, Matrix.toEuclideanLin (𝓜 y) w⟫) ∧
    𝓡 (y, r, p, z, u) = Matrix.toEuclideanLin ((jacobian P y).transpose * 𝓜 y) w -
      Γ (y, r, p, z, u) • p

/-- Settings 3.12 (set:disk) and 3.14 (set:anchored), derivative in the last argument. -/
def Disk.Du (C : Disk) (ν : Jet C.m C.k) : Mat C.m :=
  jacobian (fun v ↦ C.𝓡 (ν.1, ν.2.1, ν.2.2.1, ν.2.2.2.1, v)) ν.2.2.2.2

/-- Setting 3.14 (set:anchored). Test the graph in concatenated coordinates. -/
def DefPairMap {m k p : ℕ} (S : OMinimal) (A : Set (Point m × Point k))
    (f : Point m × Point k → Point p) : Prop :=
  S.DefSet ((fun x ↦ concatenate (concatenate x.1 x.2) (f x)) '' A)

/-- Setting 3.14 (set:anchored). Physical and radial coordinates. -/
structure Anchored extends Disk where
  W : Set (Point m)
  baseW : W ∈ toWidth.family ∧ IsOpen W
  b : Point m × Point k → Point m
  foot : ContDiffOn ℝ 2 b (W ×ˢ D) ∧ MapsTo b (W ×ˢ D) U ∧ DefPairMap S (W ×ˢ D) b
  ξ : Point m × Point k → Jet m k
  θ : Point m × Point k → Point m × Point k
  lift : MapsTo ξ (W ×ˢ D) 𝓥 ∧ MapsTo θ (W ×ˢ D) T ∧ ∀ y ∈ W, ∀ z ∈ D,
    ξ (y,z) = (y, a y, gradient a y, z, b (y,z)) ∧ θ (y,z) = (b (y,z), a y • z)
  branch : ∀ y ∈ W, ∀ z ∈ D, (toDisk.Du (ξ (y,z))).det ≠ 0 ∧
    {u ∈ U | ‖u - y‖ < a y ∧ 𝓡 (y, a y, gradient a y, z, u) = 0} = {b (y,z)}
  Λ : Point m × Point k → Point (dim m k)
  physical : EqOn Λ (Φ ∘ θ) (W ×ˢ D)
  inj : InjOn θ (W ×ˢ D) ∧ InjOn Λ (W ×ˢ D)
  images : IsOpen (θ '' (W ×ˢ D)) ∧ IsOpen (Λ '' (W ×ˢ D))
  invθ : Point m × Point k → Point m × Point k
  invΛ : Point (dim m k) → Point m × Point k
  inverse : LeftInvOn invθ θ (W ×ˢ D) ∧ LeftInvOn invΛ Λ (W ×ˢ D) ∧
    ContDiffOn ℝ 2 invθ (θ '' (W ×ˢ D)) ∧ ContDiffOn ℝ 2 invΛ (Λ '' (W ×ˢ D))
  bounded : BddAbove ((fun y ↦ ‖G y‖ + ‖(G y)⁻¹‖) '' W)
  anchor : ∀ y ∈ W, ∀ z ∈ D, (‖z‖ = 1 → b (y,z) = y) ∧
    SignType.sign (a y * ‖z‖ - a (b (y,z))) = SignType.sign (‖z‖ - 1)
  cover : ∃ E ∈ toWidth.family, ∀ u ∈ E, ∀ v : Point k, ‖v‖ ≤ K * a u →
    (u,v) ∈ θ '' (W ×ˢ D)
  transfer : ∀ E ∈ toWidth.family, ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ O ∈ toWidth.family,
    ∀ y ∈ W, ∀ z ∈ D, b (y,z) ∈ O → y ∈ E ∧
      (a (b (y,z)))⁻¹ * ‖y - b (y,z)‖ + ‖z - ((a (b (y,z)))⁻¹ * a y) • z‖ ≤ ε
  𝓞 : Set (Point m × Point k)
  admissible : 𝓞 = (W ×ˢ D) ∩ Λ ⁻¹' Ω
  H : Point m × Point k → ℝ
  energy : EqOn H (F ∘ Λ) 𝓞
  I : Set ℝ
  interval : I = Ioo (-K-1) (K+1)
  ζ : Point m × ℝ → Point m × ℝ
  radial : MapsTo ζ (W ×ˢ I) (U ×ˢ univ) ∧
    ∀ y ∈ W, ∀ r ∈ I, ζ (y,r) = (b (y,r • e), a y * r)

#print axioms Jet
#print axioms Disk
#print axioms Disk.Du
#print axioms DefPairMap
#print axioms Anchored

end NormalChart
end DefinableGradient
