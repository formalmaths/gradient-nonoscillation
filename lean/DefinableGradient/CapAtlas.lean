module

public import DefinableGradient.Bands
public import DefinableGradient.Levels

/-! # Energy labels for a parameterized family of caps -/

@[expose] public section
noncomputable section
open Set Matrix Filter Topology
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace DefinableGradient.Bands
open Polar NormalChart

/-- Lemma 5.4 (lem:cap-atlas), arguments of the selected triple and inverse label. -/
abbrev AtlasInput (D : CapData) := (Point D.C.k × ℝ) × Point (D.C.m + 1) × ℝ

/-- Lemma 5.4 (lem:cap-atlas). The block order of a selected triple. -/
abbrev AtlasTriple (D : CapData) := Point D.C.k × Point (D.C.m + 1) × Point D.C.k

/-- Lemma 5.4 (lem:cap-atlas), definability on the joint attained range. -/
def AtlasGraph (D : CapData) {n : ℕ} (f : AtlasInput D → Point n) : Prop :=
  D.C.S.DefSet ((fun z ↦ concatenate (concatenate (Cap.pair z.1) (Cap.pair z.2))
    (f z)) '' D.attained)

/-- Lemma 5.4 (eq:cap-transform, eq:cap-compactify). The dimension of the packed
coordinates is written k + (m + 1 + k) to preserve the order of the blocks. -/
def Transform (D : CapData)
    (q : Point (D.C.m + 1) → AtlasTriple D → ℝ)
    (d : Point (D.C.m + 1) → AtlasTriple D → Point (D.C.m + 1 + D.C.k.val))
    (p : Point (D.C.m + 1) → AtlasTriple D → Point (D.C.k.val + (D.C.m + 1 + D.C.k.val))) :
    Prop :=
  ∀ y ∈ D.C.polarDomain, ∀ g : AtlasTriple D,
    0 ≤ q y g ∧ q y g = ⟪g.2.1, toEuclideanLin (D.L.gbar y)⁻¹ g.2.1⟫ + ‖g.2.2‖^2 ∧
    d y g = concatenate (toEuclideanLin (D.L.gbar y)⁻¹ g.2.1) (D.L.a y • g.2.2) ∧
    p y g = concatenate g.1 (compactify (d y g))

/-- Lemma 5.4 (eq:cap-selected-limit). The first limit is joint, and the second
keeps y fixed. The trace may depend on the band, the endpoint and G. -/
def Traces (D : CapData)
    (p : Point (D.C.m + 1) → AtlasTriple D → Point (D.C.k.val + (D.C.m + 1 + D.C.k.val)))
    (f : AtlasInput D → AtlasTriple D) (ν : Point D.C.k × ℝ)
    (O : Set (Point (D.C.m + 1))) (F : Point (D.C.m + 1) × ℝ → ℝ) : Prop :=
  let n := 1 + (D.C.k.val + (D.C.m + 1 + D.C.k.val))
  let H := O ×ˢ Ioo 0 ν.2
  ∀ w ∈ ({0, ν.2} : Set ℝ), ∀ G : Point (D.C.m + 1) × ℝ → Point n,
    (∀ z ∈ H, G z = concatenate (singletonCoord (F z)) (p z.1 (f (ν, z.1, F z)))) →
    ∃ O' ∈ D.C.polarFamily, IsOpen O' ∧ O' ⊆ O ∧
    ∃ A : Point (D.C.m + 1) → Point n, D.C.S.DefMap O' A ∧ ContDiffOn ℝ 2 A O' ∧
      ∀ y ∈ O', Tendsto (fun z ↦ ‖G z - A y‖) (𝓝[H] (y, w)) (𝓝 0) ∧
        Tendsto (fun s ↦ ‖fderiv ℝ (fun u ↦ G (u, s)) y - fderiv ℝ A y‖)
          (𝓝[Ioo 0 ν.2] w) (𝓝 0)

/-- Lemma 5.4 (lem:cap-atlas). A single complexity bound, selection and inverse
label are required before quantifying over the cap parameter. -/
def CapAtlasStatement : Prop :=
  ∀ (D : CapData) q d p, Transform D q d p →
  ∃ (N : ℕ+) (f : AtlasInput D → AtlasTriple D) (S : AtlasInput D → ℝ),
    AtlasGraph D (Levels.triple ∘ f) ∧ (∀ z ∈ D.attained, ‖(f z).1‖ = 1) ∧
    AtlasGraph D (singletonCoord ∘ S) ∧ MapsTo S D.attained (Ico 0 (1 / 4)) ∧
  ∀ ν ∈ D.parameters, ∃ O ∈ D.C.polarFamily, IsOpen O ∧ O ⊆ smallDomain D.C ∧
  ∃ (j l : ℕ) (α β : Point (D.C.m + 1) → Point j) (g : Point (D.C.m + 1) → Point l)
    (F : Fin j → Point (D.C.m + 1) × ℝ → ℝ),
    let H := O ×ˢ Ioo 0 ν.2
    j + l ≤ N.val ∧ D.C.S.DefMap O α ∧ D.C.S.DefMap O β ∧ D.C.S.DefMap O g ∧
    ContDiffOn ℝ 2 α O ∧ ContDiffOn ℝ 2 β O ∧ ContDiffOn ℝ 2 g O ∧
    (∀ y ∈ D.C.polarDomain, ∀ E ∈ D.energies (D.capAt ν) y, ∀ x ∈ D.level ν y E,
      f (ν, y, E) ∈ D.level ν y E ∧ q y (f (ν, y, E)) ≤ q y x) ∧
    (∀ y ∈ O, Levels.Pieces (D.energies (D.capAt ν) y) (α y).ofLp (β y).ofLp (g y).ofLp) ∧
    (∀ i, ∀ y ∈ O, StrictMonoOn (fun s ↦ F i (y, s)) (Ioo 0 ν.2) ∧
      BijOn (fun s ↦ F i (y, s)) (Ioo 0 ν.2) (Ioo (α y i) (β y i)) ∧
      ∀ s ∈ Ioo 0 ν.2, S (ν, y, F i (y, s)) = s) ∧
    (∀ i, ContDiffOn ℝ 2 (F i) H ∧ Cap.DefGraph D.C.S H (singletonCoord ∘ F i) ∧
      ContDiffOn ℝ 2 (fun z ↦ f (ν, z.1, F i z)) H) ∧
    (∀ i, ∃ ε : Point D.C.k, (∀ j, IsSign (ε j)) ∧
      ∀ y ∈ O, ∀ E ∈ Ioo (α y i) (β y i),
        let v := deriv (fun t ↦ (f (ν, y, t)).1) E
        ⟪ε, v⟫ = ∑ j, |v j|) ∧
    (∀ i, ∀ y ∈ O, ∀ s ∈ Ioo 0 ν.2, ∀ E : ℝ, ∀ θ : Point (D.C.m + 1) × ℝ → Point D.C.k,
      (∀ z ∈ H, ‖θ z‖ = 1) → (∀ z ∈ H, θ z = (f (ν, z.1, F i z)).1) → E = F i (y, s) →
      let v := deriv (fun t ↦ θ (y, t)) s
      let x := f (ν, y, E)
      ‖v‖ ≤ 2 * D.C.k.val ∧ 0 < deriv (fun t ↦ F i (y, t)) s ∧
      deriv (fun t ↦ F i (y, t)) s = D.L.a y * ⟪x.2.2, v⟫ ∧
      gradient (fun u ↦ F i (u, s)) y =
        x.2.1 + D.L.a y • toEuclideanLin (jacobian (fun u ↦ θ (u, s)) y)ᵀ x.2.2) ∧
    ∀ i, Traces D p f ν O (F i)

#print axioms AtlasInput
#print axioms AtlasTriple
#print axioms AtlasGraph
#print axioms Transform
#print axioms Traces
#print axioms CapAtlasStatement

end DefinableGradient.Bands
