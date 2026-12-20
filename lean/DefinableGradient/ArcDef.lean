module

public import DefinableGradient.Extension
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Definability of the exceptional set for a real arc

Lemma 2.36 (lem:graph-arc), an alternative to the use of cell decomposition.
For a scalar graph on the closed unit interval the points of differentiability
in the interior are described by the quantified definition of a derivative.
-/

@[expose] public section
noncomputable section
open Set WithLp Filter Topology
namespace DefinableGradient
namespace Arc
open Minimum OMinimal

/-- Lemma 2.36 (lem:graph-arc). A strict inequality between polynomials. -/
theorem poly_lt {d : ℕ} (S : OMinimal) (hd : 0 < d) (p q : MvPolynomial (Fin d) ℝ) :
    Test S (fun x ↦ MvPolynomial.eval x.ofLp p < MvPolynomial.eval x.ofLp q) := by
  apply (S.defSet_pos hd _).mpr
  simpa only [map_sub, mem_Iio, sub_neg] using S.polynomial hd (p - q) (Iio 0) (convex_Iio 0)

/-- Lemma 2.36 (lem:graph-arc). Project a quantified variable in a definable image,
using the original real parameter to express the answer. -/
theorem exists_image {d m : ℕ} {S : OMinimal} (hd : 0 < d) (hm : 0 < m)
    {D : Set ℝ} {q : ℝ → Point m} (hq : S.DefSet (q '' D))
    {P : Point (d + m) → Prop} (hp : Test S P) :
    Test S (fun x : Point d ↦ ∃ t ∈ D, P (concatenate x (q t))) := by
  have h := Test.exists_mem hd hm hq hp
  unfold Test at h ⊢
  convert h using 1
  ext x
  constructor
  · rintro ⟨t, ht, ht'⟩
    exact ⟨q t, mem_image_of_mem q ht, ht'⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, ht'⟩
    exact ⟨t, ht, ht'⟩

/-- Lemma 2.36 (lem:graph-arc). Universal quantification by complementation. -/
theorem forall_image {d m : ℕ} {S : OMinimal} (hd : 0 < d) (hm : 0 < m)
    {D : Set ℝ} {q : ℝ → Point m} (hq : S.DefSet (q '' D))
    {P : Point (d + m) → Prop} (hp : Test S P) :
    Test S (fun x : Point d ↦ ∀ t ∈ D, P (concatenate x (q t))) := by
  simpa only [not_exists, not_and, not_not] using (exists_image hd hm hq hp.neg).neg

/-- Lemma 2.36 (lem:graph-arc). Convex real ranges for ε, δ and the candidate slope. -/
theorem real_range (S : OMinimal) {I : Set ℝ} (hi : Convex ℝ I) :
    S.DefSet (singletonCoord '' I) := by
  have h : singletonCoord '' I = {x : Point 1 | x 0 ∈ I} := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · intro hx
      refine ⟨x 0, hx, ?_⟩
      ext i
      rw [Fin.fin_one_eq_zero i]
      rfl
  rw [h]
  apply (S.defSet_pos one_pos _).mpr
  simpa using S.polynomial one_pos (MvPolynomial.X 0) I hi

/-- Lemma 2.36 (lem:graph-arc). The secant estimate with denominators cleared.
The two graph points are (x,u) and (y,v). -/
def estimate (x u l ε δ y v : ℝ) : Prop :=
  y ≠ x → (y - x) ^ 2 < δ ^ 2 →
    (v - u - (y - x) * l) ^ 2 < (ε * (y - x)) ^ 2

/-- Lemma 2.36 (lem:graph-arc). Definability of the test on seven coordinates. -/
theorem estimate_def (S : OMinimal) :
    Test S (fun z : Point 7 ↦ estimate (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6)) := by
  let X : Fin 7 → MvPolynomial (Fin 7) ℝ := MvPolynomial.X
  have h1 := poly_lt S (by decide : 0 < 7) ((X 5 - X 0) ^ 2) (X 4 ^ 2)
  have h2 := poly_lt S (by decide : 0 < 7)
    ((X 6 - X 1 - (X 5 - X 0) * X 2) ^ 2) ((X 3 * (X 5 - X 0)) ^ 2)
  have h := (((Test.cmp S (5 : Fin 7) 0).2.neg).conj (h1.conj h2.neg)).neg
  simpa only [estimate, X, map_pow, map_sub, map_mul, MvPolynomial.eval_X, not_and, not_not]
    using h

#print axioms poly_lt
#print axioms exists_image
#print axioms forall_image
#print axioms real_range
#print axioms estimate
#print axioms estimate_def


/-- Lemma 2.36 (lem:graph-arc). The point of the scalar graph over t. -/
def tag (f : ℝ → ℝ) (t : ℝ) : Point 2 :=
  concatenate (singletonCoord t) (singletonCoord (f t))

/-- Lemma 2.36 (lem:graph-arc). Recover the graph with the real parameter exposed. -/
theorem tag_def (S : OMinimal) (f : ℝ → ℝ)
    (hf : S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ f (x 0))) :
    S.DefSet (tag f '' Icc (0 : ℝ) 1) := by
  unfold DefScalar DefMap at hf
  rw [image_image] at hf
  exact hf

/-- Lemma 2.36 (lem:graph-arc). A candidate derivative at a point (x,u) of the
graph is tested against the entire graph, restricting to a punctured δ-ball. -/
def regular (f : ℝ → ℝ) (x u : ℝ) : Prop :=
  ∃ l ∈ (univ : Set ℝ), ∀ ε ∈ Ioi (0 : ℝ), ∃ δ ∈ Ioi (0 : ℝ),
    ∀ y ∈ Icc (0 : ℝ) 1, estimate x u l ε δ y (f y)

/-- Lemma 2.36 (lem:graph-arc). Four projections implement the derivative test. -/
theorem regular_def (S : OMinimal) (f : ℝ → ℝ)
    (hf : S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ f (x 0))) :
    Test S (fun z : Point 2 ↦ regular f (z 0) (z 1)) := by
  have hpos := real_range S (convex_Ioi 0)
  have hg := forall_image (by decide : 0 < 5) (by decide : 0 < 2) (tag_def S f hf)
    (estimate_def S)
  have hδ := exists_image (by decide : 0 < 4) one_pos hpos hg
  have hε := forall_image (by decide : 0 < 3) one_pos hpos hδ
  exact exists_image (by decide : 0 < 2) one_pos (real_range S convex_univ) hε

/-- Lemma 2.36 (lem:graph-arc). For positive parameters, the polynomial condition
is equivalent to the strict secant-slope estimate. -/
theorem estimate_iff (f : ℝ → ℝ) (x l y : ℝ) {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    estimate x (f x) l ε δ y (f y) ↔
      (y ≠ x → dist y x < δ → dist (slope f x y) l < ε) := by
  unfold estimate
  apply forall_congr'
  intro hy
  have hne : y - x ≠ 0 := sub_ne_zero.mpr hy
  rw [sq_lt_sq, abs_of_pos hd, sq_lt_sq, abs_mul, abs_of_pos he, Real.dist_eq,
    Real.dist_eq, slope_def_field, div_sub' hne, abs_div, div_lt_iff₀ (abs_pos.mpr hne)]

/-- Lemma 2.36 (lem:graph-arc). The closed domain used in the derivative test is a
neighborhood of each interior point, so the test captures ordinary differentiability. -/
theorem regular_iff (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    regular f x (f x) ↔ DifferentiableAt ℝ f x := by
  constructor
  · rintro ⟨l, _, h⟩
    apply HasDerivAt.differentiableAt (f' := l)
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε he
    obtain ⟨δ, hd, hg⟩ := h ε he
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds hx)
    refine ⟨min δ r, lt_min hd hr, ?_⟩
    intro y hy hdist
    have hy' : y ∈ Icc (0 : ℝ) 1 :=
      Ioo_subset_Icc_self (hsub (Metric.mem_ball.mpr (lt_min_iff.mp hdist).2))
    exact (estimate_iff f x l y he hd).mp (hg y hy') (mem_compl_singleton_iff.mp hy)
      (lt_min_iff.mp hdist).1
  · intro h
    have hs := Metric.tendsto_nhdsWithin_nhds.mp h.hasDerivAt.tendsto_slope
    refine ⟨deriv f x, trivial, ?_⟩
    intro ε he
    obtain ⟨δ, hd, hδ⟩ := hs ε he
    refine ⟨δ, hd, ?_⟩
    intro y _
    exact (estimate_iff f x _ y he hd).mpr fun hy ↦ hδ (mem_compl_singleton_iff.mpr hy)

#print axioms tag
#print axioms tag_def
#print axioms regular
#print axioms regular_def
#print axioms estimate_iff
#print axioms regular_iff


/-- Lemma 2.36 (lem:graph-arc), scalar exceptional set. Project the points of
the graph in the open interval where the quantified derivative test fails. -/
theorem bad_def (S : OMinimal) (f : ℝ → ℝ)
    (hf : S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ f (x 0))) :
    FiniteConvexUnion {t ∈ Ioo (0 : ℝ) 1 | ¬DifferentiableAt ℝ f t} := by
  have hg : Test S (fun z : Point 2 ↦ z ∈ tag f '' Icc (0 : ℝ) 1) := tag_def S f hf
  have hi : Test S (fun z : Point 2 ↦ z 0 ∈ Ioo (0 : ℝ) 1) := by
    apply (S.defSet_pos (by decide : 0 < 2) _).mpr
    simpa using S.polynomial (by decide : 0 < 2) (MvPolynomial.X 0) _ (convex_Ioo 0 1)
  have hb := hg.conj (hi.conj (regular_def S f hf).neg)
  have hp := S.project (n := 1) (m := 1) hb
  have hl := S.line ((S.defSet_pos one_pos _).mp hp)
  convert hl using 1
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    refine ⟨tag f x, ⟨mem_image_of_mem _ (Ioo_subset_Icc_self hx), hx, ?_⟩, ?_⟩
    · exact mt (regular_iff f hx).mp hn
    · exact fstCoord_concat _ _
  · rintro ⟨_, ⟨⟨y, _, rfl⟩, hy, hn⟩, he⟩
    have hxy : y = x := congrArg (fun z : Point 1 ↦ z 0) he
    subst y
    exact ⟨hy, mt (regular_iff f hy).mpr hn⟩

#print axioms bad_def

end Arc
end DefinableGradient
