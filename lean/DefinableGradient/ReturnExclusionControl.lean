module

public import DefinableGradient.ReturnExclusionControlArray
public import DefinableGradient.ReturnExclusionTests

/-! # Shared denominator and derivative controls for all the bands -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable (D : CapData) {ι : Type} {A W : Set (Point (D.C.m + 1))}
    {f : AtlasInput D → AtlasTriple D} {p : ι → Point D.C.k × ℝ}
    {G : ι → Point (D.C.m + 1) × ℝ → ℝ} {hν : ∀ i, p i ∈ D.parameters}
    {I : Set ℕ+} {α : ℕ+ → Point (D.C.m + 1) → ℝ}
    (B : ∀ i, BandData D f (hν i) A (G i))
    (hW : W ∈ D.C.polarFamily) (hw : IsOpen W) (hs : W ⊆ A)
    (hI : I.Finite)
    (hα : ∀ j, ∀ i ∈ I, ContDiffOn ℝ 2 (α i) W ∧ MapsTo (α i) W (Ioo 0 (p j).2) ∧
      D.C.S.DefScalar W (α i))

variable {V U : Set (Point (D.C.m + 1))} {b : ℝ}
local notation "μ" => (D.C.m + 1)
local notation "ℓ₀" => (Subtype.mk μ (Nat.succ_pos _) : ℕ+)

/-- Proposition 6.8 (prop:return, eq:return-derivatives through
eq:return-pair-projected). Intersect the restrictions from Lemma 5.8
inside O₄. Put all the coordinates into one finite array with zero
first entry and apply the same cover to each band separately. -/
theorem common_controls [Finite ι] (hV : V ∈ D.C.polarFamily) (hv : IsOpen V)
    (hvW : V ⊆ W) (hb : 0 < b) :
    let T := groupSections D B hW hw hs hI hα
    ∃ U ∈ D.C.polarFamily, IsOpen U ∧ U ⊆ V ∧
    ∃ (q : ℕ+) (j : Point μ → Point q),
      Packet (m := ℓ₀) (p := q) D.C.S U j ∧ (∀ y ∈ U, j y ⟨0, q.pos⟩ = 0) ∧
    ∀ W' ⊆ D.C.U, IsOpen W' →
    ∀ a : Point D.C.m → ℝ, ContDiffOn ℝ 1 a W' → (∀ x ∈ W', 0 < a x) →
    let O := Lift.cylinder W' (Ioi 0)
    ∀ (u θ : Point μ → ℝ) (M : Mat μ),
    ContDiffOn ℝ 1 u O → ContDiffOn ℝ 1 θ O →
    ∀ i, ∀ y ∈ U ∩ O, ∀ s ∈ Ioo 0 (p i).2, ∀ v : Point μ,
      u y ∈ Icc (3 / 5 : ℝ) (9 / 10) →
      (∀ w ∈ O, u w = (a (Lift.base w))⁻¹ * Lift.last w) →
      (∀ w ∈ O, θ w = (Real.sqrt (1 + u w ^ 2))⁻¹ * u w) →
      (∀ w, let K := kappa D.C * ‖toEuclideanLin M w‖
            D.L.a y * |fderiv ℝ θ y w| ≤ K ∧
            ∀ r, D.L.a y * |fderiv ℝ (fun z ↦ j z r) y w| ≤ K) →
      let t := D.L.a y
      let l := ‖toEuclideanLin M v‖
      let R := 3 * kappa D.C
      t * (T i).Γ y s v ≤ min (b * ‖v‖) (R * l) ∧ t * |fderiv ℝ u y v| ≤ R * l ∧
      ∀ z ∈ D.capAt (p i) ∩ D.dirs y, D.L.f (y, z) = G i (y, s) →
        let c := ‖D.L.p (y, z)‖ + ‖(T i).P (y, s)‖
        t * ‖(T i).vec y z - (T i).V (y, s)‖ ≤ R * b * c ∧
        t * |⟪(T i).vec y z - (T i).V (y, s), toEuclideanLin (D.L.gbar y) v⟫| ≤ R * c * l := by
  intro T
  have h (i : ι) := fixed_controls (T i) hb
  choose O ho hO _ n φ hφ hf using h
  have hVW : V ∩ W ∈ D.C.polarFamily := (inter_eq_self_of_subset_left hvW).symm ▸ hV
  obtain ⟨hU, hu⟩ := polar_intersection D hVW (hv.inter hw) ho hO
  let U := (V ∩ W) ∩ ⋂ i, O i
  have hsub (i) : U ⊆ O i := inter_subset_right.trans (iInter_subset _ i)
  have hpack (i) : Packet (m := ℓ₀) (p := n i) D.C.S U (φ i) :=
    ⟨(hφ i).1.subset (image_mono (hsub i)), (hφ i).2.1.mono (hsub i),
      D.C.S.defMap_subset (Nat.succ_pos _) (n i).pos (hφ i).2.2 hU.2.1 (hsub i)⟩
  obtain ⟨q, j, hj, hz, he⟩ := control_array (m := ℓ₀) hU.2.1 n φ hpack
  refine ⟨U, hU, hu, fun _ h ↦ h.1.1, q, j, hj, fun y _ ↦ hz y, ?_⟩
  intro W' hW' hw' a ha hp X u θ M hc hθ i y hy s ht v hval h₁ h₂ hcov
  apply hf i W' hW' hw' a ha hp u θ M hc hθ y ⟨hsub i hy.1, hy.2⟩ s ht v hval h₁ h₂
  intro w K
  refine ⟨(hcov w).1, fun k ↦ ?_⟩
  obtain ⟨r, hr⟩ := he i k
  have hcomp := (hcov w).2 r
  exact Eq.mp (congrArg (fun g : Point μ → ℝ ↦ D.L.a y * |fderiv ℝ g y w| ≤
    kappa D.C * ‖toEuclideanLin M w‖) hr) hcomp

/-- Proposition 6.8 (prop:return, eq:return-decisions).
Restriction to the control domain preserves all the decisions on O₄. -/
theorem retain_decisions (hvW : V ⊆ W) (huV : U ⊆ V) :
    let T := groupSections D B hW hw hs hI hα
    (∀ i, ∀ R ∈ (T i).tests, V ⊆ R ∨ V ∩ R = ∅) →
    U ⊆ W ∧ ∀ i, ∀ R ∈ (T i).tests, U ⊆ R ∨ U ∩ R = ∅ := by
  intro T h
  refine ⟨huV.trans hvW, fun i R hr ↦ ?_⟩
  rcases h i R hr with h'|h'
  · exact Or.inl (huV.trans h')
  · exact Or.inr (eq_empty_iff_forall_notMem.mpr fun y hy ↦
      eq_empty_iff_forall_notMem.mp h' y ⟨huV hy.1, hy.2⟩)

#print axioms common_controls
#print axioms retain_decisions

end DefinableGradient.Polar.Exclusion
