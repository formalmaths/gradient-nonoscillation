module

public import DefinableGradient.ReturnExclusionBand
public import DefinableGradient.ReturnExclusionCover

/-! # The finite cap atlas with its counts and normalized bands -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

/-- Proposition 6.8 (prop:return, eq:return-cap-level through
eq:return-band-positions). Choose the atlas before the counts and the
counts before the radius. Intersect all the cap domains, including
those with no bands. Apply trace extension to the disjoint union
of the band indices. Keep the energy components on their original
open domains for the subsequent two-leg argument. -/
theorem finite_atlas (D : CapData) {k M : ℝ} {O₀ : Set (Point (D.C.m + 1))}
    (hM : D.C.H ≤ M) (hO₀ : O₀ ∈ D.C.polarFamily) (ho₀ : IsOpen O₀)
    (hs : O₀ ⊆ smallDomain D.C) :
    let γ := gamma D.C k
    let b := threshold D.C k
    let τ := tolerance D.C k M
    let l := slope D.C k M
    ∃ (n : ℕ+) (S : AtlasInput D → ℝ) (f : AtlasInput D → AtlasTriple D),
    AtlasGraph D (singletonCoord ∘ S) ∧
    ∃ N : ℕ+, (∀ ν ∈ D.parameters, (∀ π ∈ rootParameters D.C, ∀ E s : ℝ,
      (iso {R ∈ radialDomain D S ν π E | S (ν, rootPoint D.C π R, E) = s}).encard ≤ N.val) ∧
      (∀ h : ℝ, 0 < h → ∀ ξ ∈ D.C.U, ∀ z : Point (D.C.m + 1), ∀ s a : ℝ, a ∈ Ioo b (2 * b) →
      ∀ X : Set (ℝ × ℝ), X ⊆ Ioi 0 ×ˢ univ → IsOpen X → ∀ t f : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 1 t X → ContDiffOn ℝ 1 f X → X = rowDomain D S ν h ξ →
      EqOn f (rowValue D S ν h ξ z) X →
      (∀ p ∈ X, t p = S (ν, Lift.pair ξ (p.1 * h), p.2)) →
      {p ∈ X | t p = s ∧ |f p| = a ∧
        LinearMap.det (fderiv ℝ (fun u ↦ (t u, f u)) p).toLinearMap ≠ 0}.encard ≤ N.val)) ∧
    ∃ ρ ∈ Ioo (0 : ℝ) (1 / 25), ∃ T : Set (Point D.C.k × ℝ),
      T.Finite ∧ T.Nonempty ∧ T ⊆ D.parameters ∧ (∀ ν ∈ T, ν.2 = ρ) ∧
      (128 * (n.val : ℝ) + N.val) * ρ / γ < 1 / 25 ∧
      2 * (D.C.m + 1 : ℝ) * n.val * (l + 4 * N.val / τ) * ρ / b < 1 / 25 ∧
      {z : Point D.C.k | ‖z‖ = 1} = (⋃ ν ∈ T, D.capAt (ν.1, ν.2 / 4)) ∧
    ∃ A ∈ D.C.polarFamily, IsOpen A ∧ A ⊆ O₀ ∧
    ∃ (hν : ∀ ν : T, ν.val ∈ D.parameters) (j l' : T → ℕ)
      (F : ∀ ν : T, Fin (j ν) → Point (D.C.m + 1) × ℝ → ℝ)
      (I : ∀ ν : T, Fin (l' ν) → Point (D.C.m + 1) → Set ℝ),
    ∀ ν : T, ∃ V ∈ D.C.polarFamily, IsOpen V ∧ A ⊆ V ∧ j ν ≤ n.val ∧
      (∀ i, Nonempty (BandData D f (hν ν) A (F ν i))) ∧
      (∀ i, (∀ y ∈ V, (I ν i y).Nonempty ∧ Convex ℝ (I ν i y)) ∧
        Return.DefProduct D.C.S {z : Point (D.C.m + 1) × ℝ | z.1 ∈ V ∧ z.2 ∈ I ν i z.1}) ∧
      (∀ y ∈ V, (⋃ i, (fun s ↦ F ν i (y, s)) '' Ioo 0 ν.val.2) ⊆ D.energies (D.capAt ν.val) y ∧
        (D.energies (D.capAt ν.val) y \
          ⋃ i, (fun s ↦ F ν i (y, s)) '' Ioo 0 ν.val.2).encard ≤ n.val) ∧
      (∀ i, ∀ y ∈ V, ∀ s ∈ Ioo 0 ν.val.2,
        0 < deriv (fun t ↦ F ν i (y, t)) s ∧ S (ν.val, y, F ν i (y, s)) = s) ∧
      (∀ y ∈ V, D.energies (D.capAt ν.val) y = ⋃ i, I ν i y) ∧
      ∀ J : Set ℝ, Convex ℝ J → J ⊆ times D.C V → J.Nonempty →
        MapsTo D.C.ω J (D.capAt ν.val) → ∃ i, ∀ t ∈ J, D.C.energy t ∈ I ν i (D.C.Q t) := by
  classical
  intro γ b τ l
  obtain ⟨n, S, f, hS, _, hf, _, h⟩ := atlas D hO₀ ho₀
  obtain ⟨N, hN, ρ, hρ, T, hfT, hnT, hsT, hrT, h₁, h₂, hcover⟩ :=
    counts_and_cover D hS n (k := k) hM
  let : Fintype T := hfT.fintype
  let : Nonempty T := hnT.to_subtype
  let hν := fun ν : T ↦ hsT ν.property
  choose V hV hv hv₀ j l' F I hj _ hF hI hmin he hp hsm hc hu harc using
    fun ν : T ↦ h ν.val (hν ν)
  obtain ⟨hO, ho, hsub⟩ := cap_intersection D hV hv
  have hO₁ : (⋂ ν, V ν) ⊆ O₀ := (hsub (Classical.arbitrary T)).trans (hv₀ _)
  let ι := Σ ν : T, Fin (j ν)
  let p := fun i : ι ↦ i.1.val
  let G := fun i : ι ↦ F i.1 i.2
  have he' (i : ι) (z : Point (D.C.m + 1) × ℝ) (hz : z ∈ V i.1 ×ˢ Ioo 0 (p i).2) :
      G i z ∈ D.energies (D.capAt (p i)) z.1 :=
    (he i.1 z.1 hz.1).1 (mem_iUnion.mpr ⟨i.2, z.2, hz.2, rfl⟩)
  obtain ⟨A, hA, ha, hAO, hB⟩ := bands D (A := fun i : ι ↦ V i.1) (p := p) (G := G)
    hO ho (hO₁.trans hs) (fun i ↦ hsub i.1) hf (fun i ↦ hν i.1)
    (fun i ↦ hF i.1 i.2) (fun i ↦ hmin i.1) he'
    (fun i y hy s ht ↦ (hp i.1 i.2 y hy s ht).1)
    (fun i ↦ hsm i.1 i.2) (fun i ↦ hc i.1 i.2)
  exact ⟨n, S, f, hS, N, hN, ρ, hρ, T, hfT, hnT, hsT, hrT, h₁, h₂, hcover, A, hA, ha, hAO.trans hO₁,
    hν, j, l', F, I, fun ν ↦ ⟨V ν, hV ν, hv ν, hAO.trans (hsub ν), hj ν, fun i ↦ hB ⟨ν, i⟩,
      hI ν, he ν, hp ν, hu ν, harc ν⟩⟩

#print axioms finite_atlas

end DefinableGradient.Polar.Exclusion
