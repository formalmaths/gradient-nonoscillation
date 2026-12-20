module

public import DefinableGradient.ObservationOriginalAC
public import DefinableGradient.LocalEnd
import Mathlib.Tactic.Linarith

/-! # Absolute continuity under reversal of time -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations.Clock
open Matrix AbsolutelyContinuousOnInterval


/-- Corollary 8.2 (nri:clocks, before eq:obs-energy).
Reflecting a disjoint family of half-open intervals preserves
disjointness, even though left and right endpoints are exchanged. -/
theorem reflect_disjoint {a b c d : ℝ} (h : Disjoint (uIoc a b) (uIoc c d)) :
    Disjoint (uIoc (-a) (-b)) (uIoc (-c) (-d)) := by
  apply Set.disjoint_left.mpr
  intro t h₁ h₂
  change min (-a) (-b) < t ∧ t ≤ max (-a) (-b) at h₁
  change min (-c) (-d) < t ∧ t ≤ max (-c) (-d) at h₂
  rw [min_neg_neg, max_neg_neg] at h₁ h₂
  let s := min (max a b) (max c d)
  have ht : -t < s := lt_min (by linarith) (by linarith)
  have h₃ : s ∈ uIoc a b := ⟨lt_of_le_of_lt (by linarith : min a b ≤ -t) ht, min_le_left _ _⟩
  have h₄ : s ∈ uIoc c d := ⟨lt_of_le_of_lt (by linarith : min c d ≤ -t) ht, min_le_right _ _⟩
  exact Set.disjoint_left.mp h h₃ h₄

/-- Corollary 8.2 (nri:clocks, before eq:obs-energy).
Reflect the endpoints in the absolute continuity test. Their total
length is unchanged, as are the corresponding path increments. -/
theorem reflect_ac {n : ℕ} {θ : ℝ → Point n} {a b : ℝ}
    (h : AbsolutelyContinuousOnInterval θ (-a) (-b)) :
    AbsolutelyContinuousOnInterval (fun t ↦ θ (-t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := h ε hε
  refine ⟨δ, hδ, ?_⟩
  intro E he hd
  let R : ℕ × (ℕ → ℝ × ℝ) := (E.1, fun i ↦ (-(E.2 i).1, -(E.2 i).2))
  have hs (x : ℝ) (hx : x ∈ uIcc a b) : -x ∈ uIcc (-a) (-b) := by
    rw [mem_uIcc] at hx ⊢
    rcases hx with h | h
    · exact Or.inr ⟨neg_le_neg h.2, neg_le_neg h.1⟩
    · exact Or.inl ⟨neg_le_neg h.2, neg_le_neg h.1⟩
  have hr : R ∈ disjWithin (-a) (-b) :=
    ⟨fun i hi ↦ ⟨hs _ (he.1 i hi).1, hs _ (he.1 i hi).2⟩,
      fun i hi j hj hne ↦ reflect_disjoint (he.2 hi hj hne)⟩
  exact h R hr (by simpa only [R, dist_neg_neg] using hd)

variable (C : Clock) {z : ℝ}

/-- Corollary 8.2 (nri:clocks, before eq:obs-energy).
The image zJ is also the preimage of J under the same sign map. -/
theorem oriented_eq (hz : z ∈ C.Z) :
    oriented C.I z = (fun r ↦ z * r) ⁻¹' interior C.I := by
  have h := C.hZ.2 z hz
  ext t
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact show z * (z * r) ∈ interior C.I from (sign_twice h r).symm ▸ hr
  · exact fun ht ↦ ⟨z * t, ht, sign_twice h t⟩

/-- Corollary 8.2 (nri:clocks, before eq:obs-energy).
The time domain zJ is convex, with its original orientation. -/
theorem oriented_convex (hz : z ∈ C.Z) : Convex ℝ (oriented C.I z) := by
  rw [C.oriented_eq hz]
  exact C.hI.1.interior.linear_preimage (LinearMap.mul ℝ ℝ z)

/-- Corollary 8.2 (nri:clocks, before eq:obs-energy).
Orienting the clock preserves the absolute continuity on closed time intervals. -/
theorem turn_ac (hz : z ∈ C.Z) : LocAC (turn C.θ z) (oriented C.I z) := by
  intro a ha b hb hab
  rw [C.oriented_eq hz] at ha hb
  have ha' : z * a ∈ C.I := interior_subset ha
  have hb' : z * b ∈ C.I := interior_subset hb
  change AbsolutelyContinuousOnInterval (fun r ↦ C.θ (z * r)) a b
  rcases C.hZ.2 z hz with rfl | rfl
  · simp only [neg_one_mul] at ha' hb'
    simpa only [neg_one_mul] using
      reflect_ac (C.hθ.2 _ hb' _ ha' (neg_le_neg hab)).symm
  · simp only [one_mul] at ha' hb'
    simpa only [one_mul] using C.hθ.2 a ha' b hb' hab

#print axioms reflect_disjoint
#print axioms reflect_ac
#print axioms oriented_eq
#print axioms oriented_convex
#print axioms turn_ac

end DefinableGradient.Observations.Clock
