module

public import DefinableGradient.Frontier
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Coordinate reductions for variation along a definable arc

Lemma 2.36 (lem:graph-arc). This alternative to the cell decomposition step
requires differentiability only outside a finite set. Graph projections and
the one-dimensional structure condition give the reduction to scalar functions.
-/

@[expose] public section
noncomputable section
open Set WithLp

namespace DefinableGradient.Arc
open OMinimal

/-- Lemma 2.36 (lem:graph-arc), project a graph to its time and one spatial
coordinate. The statement covers all m and does not require m to be positive. -/
theorem coord_graph (S : OMinimal) {m : ℕ} (α : ℝ → Point m)
    (hα : S.DefMap (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ α (x 0))) (i : Fin m) :
    S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ α (x 0) i) := by
  let e : Fin (1 + 1) ↪ Fin (1 + m) :=
    ⟨Fin.append (fun j : Fin 1 ↦ j.castAdd m) (fun _ : Fin 1 ↦ i.natAdd 1),
      Fin.append_injective_iff.mpr ⟨fun _ _ _ ↦ Subsingleton.elim _ _,
        fun _ _ _ ↦ Subsingleton.elim _ _, fun j _ ↦ by
          intro he
          have h := congrArg Fin.val he
          simp only [Fin.val_castAdd, Fin.val_natAdd] at h
          omega⟩⟩
  have hp := Boundary.coord_def S hα e
  rw [image_image] at hp
  have he (x : Point 1) :
      (toLp 2 (fun j ↦ concatenate x (α (x 0)) (e j)) : Point (1 + 1)) =
        concatenate x (singletonCoord (α (x 0) i)) := by
    ext j
    cases j using Fin.addCases with
    | left j => simp [e, concatenate, Fin.append_left]
    | right j =>
      simp only [e, Function.Embedding.coeFn_mk, concatenate, singletonCoord, ofLp_toLp,
        Fin.append_right]
  simp only [he] at hp
  exact hp

/-- Lemma 2.36 (lem:graph-arc), scalar sublevels on the closed interval are
finite unions of convex sets. Intersect the graph with a half-space and project. -/
theorem sublevel (S : OMinimal) (f : ℝ → ℝ)
    (hf : S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ f (x 0))) (c : ℝ) :
    FiniteConvexUnion {t ∈ Icc (0 : ℝ) 1 | f t ≤ c} := by
  let U := singletonCoord '' Icc (0 : ℝ) 1
  let G := (fun x : Point 1 ↦ concatenate x (singletonCoord (f (x 0)))) '' U
  let i := (0 : Fin 1).natAdd 1
  let B := {x : Point (1 + 1) | x i ≤ c}
  have hn : 0 < 1 + 1 := by decide
  have hb : B ∈ S.sets (1 + 1) hn := by
    simpa [B] using S.polynomial hn (MvPolynomial.X i) (Iic c) (convex_Iic _)
  have hg : G ∈ S.sets (1 + 1) hn := (S.defSet_pos hn _).mp hf
  have hd := S.project (n := 1) (m := 1)
    ((S.defSet_pos hn _).mpr (S.boolean hn hg hb).1)
  have hset : {t ∈ Icc (0 : ℝ) 1 | f t ≤ c} =
      singletonCoord ⁻¹' (fstCoord 1 1 '' (G ∩ B)) := by
    ext t
    constructor
    · rintro ⟨ht, hft⟩
      refine ⟨_, ⟨⟨singletonCoord t, mem_image_of_mem _ ht, rfl⟩, ?_⟩, fstCoord_concat _ _⟩
      simpa only [B, i, mem_ofPred_eq, concatenate, singletonCoord, ofLp_toLp,
        Fin.append_right] using hft
    · rintro ⟨_, ⟨⟨x, ⟨s, hs, rfl⟩, rfl⟩, hB⟩, he⟩
      rw [fstCoord_concat] at he
      have hst : s = t := congrArg (fun z : Point 1 ↦ z 0) he
      subst s
      exact ⟨hs, by simpa only [B, i, mem_ofPred_eq, concatenate, singletonCoord, ofLp_toLp,
        Fin.append_right] using hB⟩
  rw [hset]
  exact S.line ((S.defSet_pos one_pos _).mp hd)

/-- Lemma 2.36 (lem:graph-arc), a convex piece of the scalar exceptional set
contains at most one point by density of differentiability. -/
theorem scalar_finite (f : ℝ → ℝ)
    (hd : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 1 → a < b → ∃ x ∈ Ioo a b, DifferentiableAt ℝ f x)
    (hb : FiniteConvexUnion {t ∈ Ioo (0 : ℝ) 1 | ¬DifferentiableAt ℝ f t}) :
    {t ∈ Ioo (0 : ℝ) 1 | ¬DifferentiableAt ℝ f t}.Finite := by
  obtain ⟨P, hp, hc, he⟩ := hb
  have hsingle (A : Set ℝ) (ha : A ∈ P) : A.Subsingleton := by
    have hsub : A ⊆ {t ∈ Ioo (0 : ℝ) 1 | ¬DifferentiableAt ℝ f t} :=
      he ▸ subset_sUnion_of_mem ha
    have hlt (a b : ℝ) (ha' : a ∈ A) (hb' : b ∈ A) (hab : a < b) : False := by
      obtain ⟨x, hx, hd'⟩ := hd (hsub ha').1.1.le (hsub hb').1.2.le hab
      exact (hsub ((hc A ha).ordConnected.out ha' hb' (Ioo_subset_Icc_self hx))).2 hd'
    intro a ha' b hb'
    exact le_antisymm (le_of_not_gt (hlt b a hb' ha')) (le_of_not_gt (hlt a b ha' hb'))
  rw [← he]
  exact hp.sUnion (fun A ha ↦ (hsingle A ha).finite)

/-- Lemma 2.36 (lem:graph-arc), reduction to scalar density and scalar
definability of the nondifferentiability set. The finite union of the
exceptional sets for all coordinates and for g suffices. -/
theorem finite_bad (S : OMinimal) (m : ℕ) (α : ℝ → Point m) (g : ℝ → ℝ)
    (hc : ContinuousOn α (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hα : S.DefMap (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ α (x 0)))
    (hfg : S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ g (x 0)))
    (hdense : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
      (∀ c : ℝ, FiniteConvexUnion {t ∈ Icc (0 : ℝ) 1 | f t ≤ c}) →
      ∀ {a b : ℝ}, 0 ≤ a → b ≤ 1 → a < b → ∃ x ∈ Ioo a b, DifferentiableAt ℝ f x)
    (hbad : ∀ f : ℝ → ℝ, S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ f (x 0)) →
      FiniteConvexUnion {t ∈ Ioo (0 : ℝ) 1 | ¬DifferentiableAt ℝ f t}) :
    {t ∈ Ioo (0 : ℝ) 1 | ¬ (DifferentiableAt ℝ α t ∧ DifferentiableAt ℝ g t)}.Finite := by
  have scalar (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1))
      (hf' : S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ f (x 0))) :
      {t ∈ Ioo (0 : ℝ) 1 | ¬DifferentiableAt ℝ f t}.Finite :=
    scalar_finite f (hdense f hf (sublevel S f hf')) (hbad f hf')
  have hi (i : Fin m) :
      {t ∈ Ioo (0 : ℝ) 1 | ¬DifferentiableAt ℝ (fun s ↦ α s i) t}.Finite :=
    scalar _ ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_continuousOn hc)
      (coord_graph S α hα i)
  apply ((Set.finite_iUnion hi).union (scalar g hg hfg)).subset
  rintro t ⟨ht, h⟩
  by_contra he
  apply h
  refine ⟨differentiableAt_euclidean.mpr fun i ↦ ?_, ?_⟩
  · by_contra hn
    exact he (Or.inl (mem_iUnion.mpr ⟨i, ht, hn⟩))
  · by_contra hn
    exact he (Or.inr ⟨ht, hn⟩)

#print axioms coord_graph
#print axioms sublevel
#print axioms scalar_finite
#print axioms finite_bad

end DefinableGradient.Arc

