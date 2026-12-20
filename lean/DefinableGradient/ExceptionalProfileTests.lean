module

public import DefinableGradient.ExceptionalProfileCone
public import DefinableGradient.NoReturnSpeed

/-! # The cutoffs, tests and refined family -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ExceptionalProfile
open Matrix OMinimal Formula Minimum Time FrameRows

variable (C : Width) {O : Set (Point C.m)} {K H : ℝ} {A : Mat C.k}
  {R : Matrix (Fin C.k) (Fin C.m) ℝ}
  {b : ℝ → Point C.m} {ζ v : ℝ → Point C.k}
open Visits
open Exceptional Blocks
variable {p e : Point C.k} {𝓐 : Set (Set (Point (dim C.m C.k)))}
  {w : ℕ → Point C.k} {f g : Point C.m → ℝ} {θ : ℝ}

/-- Lemma 3.35 (nri:r3:good, eq:s3-tests). The admissible cutoffs 𝒵. -/
def cutoffs : Set (Point C.m → ℝ) :=
  {f | C.S.DefScalar C.U f ∧ MapsTo f C.U (Icc 0 1) ∧ HasLimit C.𝓓 C.𝓙 (f ∘ C.B) 0}

/-- Lemma 3.35 (nri:r3:good, eq:s3-tests). Use σ and ψ in the
axial and orthogonal tests, respectively. -/
def test (K : ℝ) (b : ℝ → Point C.m) (v : ℝ → Point C.k) (p e : Point C.k)
    (θ : ℝ) (f : Point C.m → ℝ) : Set ℝ :=
  {t ∈ good C b ∩ disk C K | f (C.B t) < ⟪e,v t - p⟫ ∧ ⟪e,v t - p⟫ < θ ∧
    ‖Polar.project e (v t - p)‖ < θ * ⟪e,v t - p⟫}

/-- Lemma 3.35 (nri:r3:good, eq:s3-refinement). Relative supersets of
intersections with the cone tests. -/
def refinement (K : ℝ) (b : ℝ → Point C.m) (v : ℝ → Point C.k) (p e : Point C.k) :
    Set (Set ℝ) :=
  {W | W ⊆ C.J ∧ ∃ X ∈ C.𝓓, ∃ θ ∈ Ioo (0 : ℝ) 1, ∃ f ∈ cutoffs C,
    X ∩ test C K b v p e θ f ⊆ W}

/-- Lemma 3.35 (nri:r3:good, eq:s3-tests), the zero cutoff. -/
theorem zero_cutoff : (fun _ ↦ (0 : ℝ)) ∈ cutoffs C := by
  refine ⟨Barrier.NoReturn.const_def C.width.2.2 0, fun _ _ ↦ ⟨le_rfl,zero_le_one⟩,?_⟩
  intro ε hε
  simpa only [Function.comp_def,sub_zero,norm_zero,hε, and_true, ofPred_mem_eq] using
    (C.visits.1 : C.𝓙 ∈ C.𝓓)

/-- Lemma 3.35 (nri:r3:good, eq:s3-refinement), take the larger of
two admissible cutoffs. -/
theorem max_cutoff (hf : f ∈ cutoffs C) (hg : g ∈ cutoffs C) :
    (fun x ↦ max (f x) (g x)) ∈ cutoffs C := by
  constructor
  · refine Barrier.NoReturn.combine hf.1 hg.1
      (fun a b c ↦ (a ≤ b ∧ c = b) ∨ (b ≤ a ∧ c = a))
      (fun a b c ↦ ((a.le b C.S).conj (c.eq b C.S)).disj ((b.le a C.S).conj (c.eq a C.S))) ?_
    intro x _ r
    rcases le_total (f x) (g x) with h|h
    · rw [max_eq_right h]
      constructor
      · rintro (⟨_,rfl⟩|⟨h',rfl⟩)
        · rfl
        · exact h.antisymm h'
      · exact fun hr ↦ Or.inl ⟨h,hr⟩
    · rw [max_eq_left h]
      constructor
      · rintro (⟨h',rfl⟩|⟨_,rfl⟩)
        · exact h.antisymm h'
        · rfl
      · exact fun hr ↦ Or.inr ⟨h,hr⟩
  refine ⟨fun _ hx ↦ ⟨le_max_of_le_left (hf.2.1 hx).1,
    max_le (hf.2.1 hx).2 (hg.2.1 hx).2⟩,?_⟩
  intro ε hε
  refine C.time.upward (C.time.inter (hf.2.2 _ hε) (hg.2.2 _ hε)) ?_
    (fun _ h ↦ C.time.domain C.visits.1 h.1)
  intro t h
  refine ⟨h.1.1,?_⟩
  rw [Function.comp_apply]
  rcases max_choice (f (C.B t)) (g (C.B t)) with h'|h'
  · rw [h']; exact h.1.2
  · rw [h']; exact h.2.2

#print axioms cutoffs
#print axioms test
#print axioms refinement
#print axioms zero_cutoff
#print axioms max_cutoff

end DefinableGradient.NormalChart.ExceptionalProfile
