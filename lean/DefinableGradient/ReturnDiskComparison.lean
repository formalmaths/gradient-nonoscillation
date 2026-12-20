module

public import DefinableGradient.ReturnDiskPacket
public import DefinableGradient.VisitWorkOriginal

/-! # The joint disk comparison and its level range -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.DiskWork
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

open Visits Visits.DiskWork
variable (C : DiskVisits) {W E U : Set (Point C.m)} {q p : ℕ+}
    {Z : Point C.m → Point q} {ψ : Point C.m → Point p}
    {κ ε K : ℝ} {y : Point C.m} {R : ℝ} {O : Set (Point C.m × ℝ)}
    {L : Point C.m × ℝ → Mat (C.m + 1)}
local notation "𝓘" => Icc (1 / 2 : ℝ) 1
local notation "b₀" => diskFoot C.toAnchored
local notation "u₀" => (fun x : Point C.m × ℝ ↦ (C.a (Prod.fst x))⁻¹ * Prod.snd x)
local notation "B₀" => Set.ofPred (fun z ↦ z ∈ O ∧ u₀ z ∈ Icc (3 / 5) (9 / 10))

/-- Lemma 6.5 (lem:return-work, eq:return-level, eq:return-selected,
eq:return-arcs). Restrict to the common base and select the level profile
with the identity projection. Both velocity rows use the same ψ. -/
def disk_comparison (hU : U ∈ C.family) (ho : IsOpen U) (hs : U ⊆ C.W)
    (hK : 1 ≤ K) (hc : ContDiffOn ℝ 2 ψ U) (hb : Bornology.IsBounded (ψ '' U))
    (hd : C.S.DefMap U ψ)
    (hf : ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ V ∈ C.family, V ⊆ U ∧ ∀ y ∈ V,
    ∀ z ∈ C.Sdisk, (y, z) ∈ C.𝓞 →
      max ‖(pulled C (y, z)).1 +
        toEuclideanLin (C.G y)⁻¹ (gradient (fun u ↦ C.H (u, z)) y)‖
        ‖C.a y • (pulled C (y, z)).2 + vertical C (y, z)‖ ≤
      ε * ‖vertical C (y, z)‖ + K * C.a y * ‖fderiv ℝ ψ y (pulled C (y, z)).1‖) :
    Levels.Comparison :=
  let A := level C hU ho hs
  let ht := restricted_family C hU ho
  { toProfile := selected A
    T := {E ∈ C.family | E ⊆ U}
    family := ht.1
    slow := ht.2
    pDim := p
    L := K
    constant := hK
    ψ := ψ
    packet := ⟨hc, hb, hd⟩
    Y := fun z ↦ (pulled C z).1
    Z := fun z ↦ (pulled C z).2
    tangent := fun _ _ ↦ Rotation.act_one _
    visits := fun V ↦ A.DK ∩ (V ×ˢ C.Sdisk)
    restriction := fun _ _ ↦ rfl
    p := fun z ↦ ‖fderiv ℝ ψ z.1 (pulled C z).1‖
    speed := fun _ _ ↦ rfl
    inequalities := by
      intro τ hτ
      obtain ⟨V, hV, hvu, hv⟩ := hf (min τ (1/2))
        ⟨lt_min hτ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
      refine ⟨V, ⟨hV, hvu⟩, fun z hz ↦ ?_⟩
      exact (hv z.1 hz.2.1 z.2 hz.2.2 hz.1.1.1).trans (add_le_add_left
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)) _) }

#print axioms disk_comparison

/-- Lemma 6.5 (lem:return-work, eq:return-range). The restricted full
levels give the prescribed range at every point of the retained base. -/
theorem range_mem (hU : U ∈ C.family) (ho : IsOpen U) (hs : U ⊆ C.W)
    (hy : y ∈ U) (a : ℝ) (hK : C.K = 1) :
    (y, a) ∈ (level C hU ho hs).E ↔ ∃ z ∈ C.Sdisk, (y, z) ∈ C.𝓞 ∧ C.H (y, z) = a := by
  constructor
  · rintro ⟨_, z, ⟨hz, h⟩, he⟩
    exact ⟨z, hz, h.1.1, he⟩
  · rintro ⟨z, hz, hm, he⟩
    have hD : z ∈ C.D := by
      rw [C.disk, hK]
      rw [C.closedDisk, hK] at hz
      exact Metric.closedBall_subset_ball (lt_add_one _) hz
    exact ⟨hy, z, ⟨hz, ⟨hm, hy, hD⟩, hy, hz⟩, he⟩

#print axioms range_mem

end DefinableGradient.Return.DiskWork
