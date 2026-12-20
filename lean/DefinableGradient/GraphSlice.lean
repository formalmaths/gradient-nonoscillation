module

public import DefinableGradient.SliceRatio
public import DefinableGradient.SliceQuotient
public import DefinableGradient.GraphLift

/-! # Avoidance and clearance for each lower-dimensional scalar graph -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped NNReal
namespace DefinableGradient
open Time Formula Minimum OMinimal
namespace SliceLimit
variable {S : OMinimal} {J : Set ℝ} {𝓓 : Set (Set ℝ)} {n j : ℕ}
open Blocks
variable {d : ℕ+} {x : ℝ → Point d}

/-- Lemma 2.44 (lem:minimal-graph), eq:graph-lift through eq:graph-quotient.
The exceptional set is avoided before completeness of b is used. -/
theorem one_graph (ht : IsTimeFilter J 𝓓) (hd : d.val = j + 1 + n)
    (hlo : LowerDirections S d J x 𝓓 (j + 1)) (R : Point d ≃ₗᵢ[ℝ] Point d)
    {h : Point (j + 1) → Point n} {b : ℝ → Point (j + 1)} {w : ℝ → Point n}
    (hh : S.DefMap univ h) (hlip : ∃ L, LipschitzWith L h)
    (hcoord : ∀ t ∈ J, SplitCoords (R (x t)) (b t) (h (b t) + w t))
    (hn : NoLimitingDirection 𝓓 J w)
    (U : Point (j + 1) ≃ₗᵢ[ℝ] Point (j + 1)) (η : Point j → Point 1)
    (hη : S.DefMap univ η) (hL : ∃ L, LipschitzWith L η) :
    let e := fun t ↦ last j 1 (U (b t)) - η (fstCoord j 1 (U (b t)))
    (∀ᶠ t in along ht, e t 0 ≠ 0) ∧
      (0 < n → CompleteOpenType S J 𝓓 J b → ∀ ε : ℝ, 0 < ε →
       ∀ᶠ t in along ht, ‖w t‖ < ε * |e t 0|) := by
  intro e
  let u := fun z ↦ U.symm (concatenate (fstCoord j 1 (U z)) (η (fstCoord j 1 (U z))))
  let Δ := fun t ↦ h (b t) - h (u (b t))
  have hl := graph_lift_direction hd hlo R hh hlip hcoord U hη hL
  obtain ⟨L, hL'⟩ := hlip
  have hD (t : ℝ) : ‖Δ t‖ ≤ (L : ℝ) * |e t 0| := by
    have he : dist (b t) (u (b t)) = |e t 0| := slice_dist U η (b t)
    rw [← he, ← dist_eq_norm]
    exact hL'.dist_le_mul _ _
  have hne := avoid ht hn L.coe_nonneg hD hl
  refine ⟨hne, ?_⟩
  intro hn' hb
  obtain ⟨c, hc⟩ := slice_quotient (n := ⟨n, hn'⟩) ht hb hh ⟨L, hL'⟩ U hη hne
  exact small ht hn L.coe_nonneg hD hl hc

/-- Lemma 2.44 (lem:minimal-graph), no wall exists in dimension zero. -/
theorem no_wall (A : Set (Point 0)) (ha : IsWall S A) : False := by
  obtain ⟨z, hz⟩ := ha.1
  have he : A = univ := eq_univ_of_forall fun y ↦ (Subsingleton.elim z y) ▸ hz
  have h := ha.2.2.2
  simp only [he, dimension_point, Nat.cast_zero, lt_self_iff_false] at h

#print axioms one_graph
#print axioms no_wall
end SliceLimit
end DefinableGradient
