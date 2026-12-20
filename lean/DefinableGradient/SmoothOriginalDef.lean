module

public import DefinableGradient.SmoothOriginalMetric
public import DefinableGradient.SmoothOriginalSigns
public import DefinableGradient.Unary

/-! # The metric is outside every o-minimal structure -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples.Smooth
open Real Polynomial
open scoped ContDiff

open Formula OMinimal Minimum NormalChart

/-- Proposition 9.1(iii)(b) (prop:smooth-crossings). A finite union
of convex sets with infimum zero in (0, δ) contains a right interval.
Thus its relative complement cannot also have infimum zero. -/
theorem no_cells {δ : ℝ} {A : Set ℝ} (ha : A ⊆ Ioo 0 δ)
    (h : IsGLB A 0) (h' : IsGLB (Ioo 0 δ \ A) 0) :
    ¬FiniteConvexUnion A := by
  intro hf
  have he : ∃ᶠ t in 𝓝[>] 0, t ∈ A := by
    intro hn
    obtain ⟨d, hd, hds⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
    exact hd.not_ge (h.2 (fun t ht ↦ le_of_not_gt (fun hl ↦ hds ⟨(ha ht).1, hl⟩ ht)))
  obtain ⟨d, hd, hds⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (Unary.right_interval hf he)
  exact hd.not_ge (h'.2 (fun t ht ↦ le_of_not_gt (fun hl ↦ ht.2 (hds ⟨ht.1.1, hl⟩))))

/-- Proposition 9.1(iii)(b) (prop:smooth-crossings).
Pull back the off-diagonal test by x ↦ (x, 0). The graph of a definable
matrix would make A definable and hence a finite union of convex sets. -/
theorem not_definable {M : Point 2 → Mat 2} {δ : ℝ} {b : ℝ → ℝ}
    (hs : ∀ x ∈ Ioo (0 : ℝ) δ, (0 < b x ↔ M (pair x 0) 0 1 < 0))
    (hi : let A := {x ∈ Ioo 0 δ | 0 < b x}
          IsGLB A 0 ∧ IsGLB (Ioo 0 δ \ A) 0) (S : OMinimal) :
    ¬S.DefMatrix {w : Point 2 | w 0 ∈ Ioo (-δ) δ} M := by
  intro hm
  let U := {w : Point 2 | w 0 ∈ Ioo (-δ) δ}
  let g := fun t : Point 1 ↦ pair (t 0) 0
  have hg : Tuple g := by
    intro i
    fin_cases i
    · exact coord 0
    · exact Formula.const 0
  have hd : S.DefMap U (flatten ∘ M) := hm
  let P := fun t (v : Point (2 * 2)) ↦
    (g t ∈ U ∧ v = (flatten ∘ M) (g t)) ∧ unflat 2 2 v 0 1 < 0
  have he : Test S (fun t ↦ ∃ v, P t v) :=
    exists_point one_pos (by decide) (P := P)
      ((graph hd (by decide) (by decide) (hg.lift _) (second _ _)).conj
        ((second _ _ (finProdFinEquiv (0, 1))).lt (Formula.const 0) S))
  let A := {x ∈ Ioo 0 δ | 0 < b x}
  have ht : Test S (fun t : Point 1 ↦ t 0 ∈ A) := by
    apply iff_test (((coord 0).inSet S (convex_Ioo 0 δ)).conj he)
    intro t
    constructor
    · rintro ⟨hx, v, ⟨_, rfl⟩, hv⟩
      rw [Function.comp_apply, unflat_flatten] at hv
      exact ⟨hx, (hs _ hx).mpr hv⟩
    · intro hx
      have hu : g t ∈ U := ⟨(neg_neg_of_pos (hx.1.1.trans hx.1.2)).trans hx.1.1, hx.1.2⟩
      refine ⟨hx.1, _, ⟨hu, rfl⟩, ?_⟩
      rw [Function.comp_apply, unflat_flatten]
      exact (hs _ hx.1).mp hx.2
  exact no_cells (A := A) (fun _ h ↦ h.1) hi.1 hi.2
    (S.line ((S.defSet_pos one_pos _).mp ht))

#print axioms no_cells
#print axioms not_definable

end DefinableGradient.Examples.Smooth
