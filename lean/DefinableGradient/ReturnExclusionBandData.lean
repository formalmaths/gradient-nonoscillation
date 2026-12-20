module

public import DefinableGradient.ReturnExclusionBandPacket

/-! # Band data with the cap, base and energy fixed -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable (D : CapData)
local notation "κ" => D.C.k.val
local notation "μ" => (D.C.m + 1)
local notation "δ" => (κ + (μ + κ))
variable {f : AtlasInput D → AtlasTriple D} {ν : Point D.C.k × ℝ}
    {F : Point (D.C.m + 1) × ℝ → ℝ} {O : Set (Point (D.C.m + 1))}

/-- Proposition 6.8 (prop:return, eq:return-normalization through
eq:return-band-positions). Data of Setting 5.5 with the given cap,
selector, cylinder and increasing energy retained as parameters. The
endpoint maps are furnished by Lemma 5.3. -/
structure BandData (f : AtlasInput D → AtlasTriple D) (hν : ν ∈ D.parameters)
    (O : Set (Point μ)) (F : Point μ × ℝ → ℝ) where
  E : ℝ → Point μ → ℝ
  σEnd : ℝ → Point μ → Point κ
  hEnd : ℝ → Point μ → Point (μ + κ)
  vEnd : ℝ → Point μ → Point μ
  pEnd : ℝ → Point μ → Point κ
  mEnd : ℝ → Point μ → ℝ
  base : O ∈ D.C.polarFamily ∧ IsOpen O ∧ O ⊆ smallDomain D.C
  regular :
    let X : Point (D.C.m + 1) × ℝ → AtlasTriple D := fun z ↦ f (ν, z.1, F z)
    let σ := fun z ↦ (X z).1
    let H := O ×ˢ Ioo 0 ν.2
    ContDiffOn ℝ 2 F H ∧ Cap.DefGraph D.C.S H (singletonCoord ∘ F) ∧
    ContDiffOn ℝ 2 σ H ∧ Cap.DefGraph D.C.S H σ ∧ MapsTo σ H (D.capAt ν) ∧
    ContDiffOn ℝ 2 (bandV D X) H ∧ Cap.DefGraph D.C.S H (bandV D X) ∧
    ContDiffOn ℝ 2 (bandP D X) H ∧ Cap.DefGraph D.C.S H (bandP D X)
  ends : ∀ r ∈ ({0, ν.2} : Set ℝ),
    ContDiffOn ℝ 2 (E r) O ∧ D.C.S.DefScalar O (E r) ∧
    ContDiffOn ℝ 2 (σEnd r) O ∧ D.C.S.DefMap O (σEnd r) ∧ MapsTo (σEnd r) O (D.capAt ν) ∧
    ContDiffOn ℝ 2 (hEnd r) O ∧ D.C.S.DefMap O (hEnd r)
  labels : ∀ y ∈ O,
    let I := Ioo (E 0 y) (E ν.2 y)
    E 0 y < E ν.2 y ∧ StrictMonoOn (fun s ↦ F (y, s)) (Ioo 0 ν.2) ∧
    BijOn (fun s ↦ F (y, s)) (Ioo 0 ν.2) I ∧ I ⊆ D.energies (D.capAt ν) y
  limit_data :
    let X : Point (D.C.m + 1) × ℝ → AtlasTriple D := fun z ↦ f (ν, z.1, F z)
    ∀ t ∈ O ×ˢ Ioo 0 ν.2,
    ((X t).1, toEuclideanLin (D.L.gbar t.1) (bandV D X t), (D.L.a t.1)⁻¹ • bandP D X t) ∈
      D.level ν t.1 (F t) ∧
    ∀ z ∈ D.capAt ν ∩ D.dirs t.1, D.L.f (t.1, z) = F t →
      D.cost t.1 (bandV D X t) (bandP D X t) ≤ D.mass t.1 z
  derivatives :
    let X : Point (D.C.m + 1) × ℝ → AtlasTriple D := fun z ↦ f (ν, z.1, F z)
    let σ := fun z ↦ (X z).1
    ∀ y ∈ O, ∀ s ∈ Ioo 0 ν.2,
    gradient (fun z ↦ F (z, s)) y = toEuclideanLin (D.L.gbar y) (bandV D X (y, s)) +
      toEuclideanLin (jacobian (fun z ↦ σ (z, s)) y).transpose (bandP D X (y, s)) ∧
    0 < deriv (fun t ↦ F (y, t)) s ∧
    deriv (fun t ↦ F (y, t)) s = ⟪bandP D X (y, s), deriv (fun t ↦ σ (y, t)) s⟫ ∧
    ‖deriv (fun t ↦ σ (y, t)) s‖ ≤ 2 * (κ : ℝ)
  limits :
    let X : Point (D.C.m + 1) × ℝ → AtlasTriple D := fun z ↦ f (ν, z.1, F z)
    let σ := fun z ↦ (X z).1
    let h := fun z ↦ compactify (concatenate (bandV D X z) (bandP D X z))
    ∀ y ∈ O, ∀ r ∈ ({0, ν.2} : Set ℝ),
    Tendsto (fun t ↦ (F t, σ t, h t)) (𝓝[O ×ˢ Ioo 0 ν.2] (y, r))
      (𝓝 (E r y, σEnd r y, hEnd r y)) ∧
    Tendsto (fun s ↦ ‖gradient (fun z ↦ F (z, s)) y - gradient (E r) y‖ +
      ‖fderiv ℝ (fun z ↦ σ (z, s)) y - fderiv ℝ (σEnd r) y‖) (𝓝[Ioo 0 ν.2] r) (𝓝 0)
  trace : ∀ r ∈ ({0, ν.2} : Set ℝ), ∀ y ∈ O,
    concatenate (vEnd r y) (pEnd r y) = decode (hEnd r y) ∧
    0 ≤ mEnd r y ∧ mEnd r y = D.cost y (vEnd r y) (pEnd r y)

/-- Proposition 6.8 (prop:return, eq:return-minimum and eq:return-traces).
The actual instance of Setting 5.5 on the common open restriction.
The energy and normalized selection remain definitionally those of
the given atlas. -/
def BandData.band {D : CapData} {f : AtlasInput D → AtlasTriple D} {ν : Point D.C.k × ℝ}
    {hν : ν ∈ D.parameters} {O : Set (Point (D.C.m + 1))} {F : Point (D.C.m + 1) × ℝ → ℝ}
    (B : BandData D f hν O F) : Band :=
  let X : Point (D.C.m + 1) × ℝ → AtlasTriple D := fun z ↦ f (ν, z.1, F z)
  { toCapData := ⟨D.C,D.L,ν.1,ν.2,hν.1,hν.2⟩
    O := O
    base := B.base
    F := F
    σ := fun z ↦ (X z).1
    V := bandV D X
    P := bandP D X
    h := fun z ↦ compactify (concatenate (bandV D X z) (bandP D X z))
    M := fun z ↦ D.cost z.1 (bandV D X z) (bandP D X z)
    E := B.E
    σEnd := B.σEnd
    hEnd := B.hEnd
    vEnd := B.vEnd
    pEnd := B.pEnd
    mEnd := B.mEnd
    regular := B.regular
    selected := fun _ hz ↦ ⟨D.cost_nonneg (B.base.1.1 hz.1) _ _,rfl,rfl⟩
    ends := B.ends
    labels := B.labels
    limit_data := B.limit_data
    derivatives := B.derivatives
    limits := B.limits
    trace := B.trace }

#print axioms BandData
#print axioms BandData.band

end DefinableGradient.Polar.Exclusion
