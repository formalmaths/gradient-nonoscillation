module

public import DefinableGradient.ArcCoords
public import DefinableGradient.ArcDense
public import DefinableGradient.ArcDef
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Simultaneous smooth pieces of a definable arc

Lemma 2.36 (lem:graph-arc). For the one-dimensional cell decomposition
step, remove the exceptional times for differentiability, then the
exceptional times for continuity of each coordinate derivative.
-/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Arc

/-- Lemma 2.36 (lem:graph-arc), the scalar C¹ criterion on the open
complement of the finite exceptional set. -/
theorem smooth_on_open (f : ℝ → ℝ) {U : Set ℝ} (ho : IsOpen U)
    (hd : ∀ t ∈ U, DifferentiableAt ℝ f t)
    (hc : ∀ t ∈ U, ContinuousAt (deriv f) t) : ContDiffOn ℝ 1 f U := by
  refine (contDiffOn_one_iff_derivWithin ho.uniqueDiffOn).mpr
    ⟨fun t ht ↦ (hd t ht).differentiableWithinAt, ?_⟩
  have h : ContinuousOn (deriv f) U := fun t ht ↦ (hc t ht).continuousWithinAt
  exact h.congr (fun _ ht ↦ derivWithin_of_isOpen ho ht)

/-- Lemma 2.36 (lem:graph-arc), the common C¹ pieces for the arc and g.
The last two inputs are the scalar derivative graph and scalar continuity
theorems, stated for the given structure and interval. -/
theorem pieces (S : OMinimal) (m : ℕ) (α : ℝ → Point m) (g : ℝ → ℝ)
    (hc : ContinuousOn α (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hα : S.DefMap (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ α (x 0)))
    (hfg : S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ g (x 0)))
    (hder : ∀ f : ℝ → ℝ, S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ f (x 0)) →
      S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ deriv f (x 0)))
    (hdisc : ∀ f : ℝ → ℝ, S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ f (x 0)) →
      {t ∈ Ioo (0 : ℝ) 1 | ¬ContinuousAt f t}.Finite) :
    ∃ E : Set ℝ, E.Finite ∧ ContDiffOn ℝ 1 α (Ioo 0 1 \ E) ∧
      ContDiffOn ℝ 1 g (Ioo 0 1 \ E) := by
  let B := {t ∈ Ioo (0 : ℝ) 1 | ¬(DifferentiableAt ℝ α t ∧ DifferentiableAt ℝ g t)}
  let D := fun f : ℝ → ℝ ↦ {t ∈ Ioo (0 : ℝ) 1 | ¬ContinuousAt (deriv f) t}
  let E := B ∪ D g ∪ ⋃ i : Fin m, D (fun t ↦ α t i)
  have hb : B.Finite := finite_bad S m α g hc hg hα hfg dense_diff (bad_def S)
  have hdg : (D g).Finite := hdisc _ (hder g hfg)
  have hdi (i : Fin m) : (D (fun t ↦ α t i)).Finite :=
    hdisc _ (hder _ (coord_graph S α hα i))
  have he : E.Finite := (hb.union hdg).union (Set.finite_iUnion hdi)
  have ho : IsOpen (Ioo 0 1 \ E) := isOpen_Ioo.sdiff he.isClosed
  have hd (t : ℝ) (ht : t ∈ Ioo 0 1 \ E) : DifferentiableAt ℝ α t ∧ DifferentiableAt ℝ g t := by
    by_contra hn
    exact ht.2 (Or.inl (Or.inl ⟨ht.1, hn⟩))
  refine ⟨E, he, contDiffOn_euclidean.mpr fun i ↦ ?_, ?_⟩
  · refine smooth_on_open _ ho (fun t ht ↦ differentiableAt_euclidean.mp (hd t ht).1 i) ?_
    intro t ht
    by_contra hn
    exact ht.2 (Or.inr (mem_iUnion.mpr ⟨i, ht.1, hn⟩))
  · refine smooth_on_open _ ho (fun t ht ↦ (hd t ht).2) ?_
    intro t ht
    by_contra hn
    exact ht.2 (Or.inl (Or.inr ⟨ht.1, hn⟩))

#print axioms smooth_on_open
#print axioms pieces

end DefinableGradient.Arc

