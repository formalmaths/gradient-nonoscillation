module

public import DefinableGradient.ArcDef
import Mathlib.Tactic.FinCases

/-!
# The derivative of a definable real arc

Lemma 2.36 (lem:graph-arc). To obtain intervals of continuous differentiability,
we first describe the graph of the derivative. The two endpoint values of the
ambient derivative are separate real parameters.
-/

@[expose] public section
noncomputable section
open Set WithLp Filter Topology
namespace DefinableGradient
namespace Arc
open Minimum OMinimal

/-- Lemma 2.36 (lem:graph-arc). Pull a test back by an arbitrary coordinate selection. -/
theorem coordinate_test {n d : ℕ} {S : OMinimal} (hn : 0 < n) (hd : 0 < d)
    {P : Point n → Prop} (hp : Test S P) (i : Fin n → Fin d) :
    Test S (fun x ↦ P (Test.vec i x)) := by
  have hm := Test.same S (fun k ↦ (i k).castAdd n) (fun k ↦ k.natAdd d)
  have h := Test.exists_mem hd hn hp hm
  unfold Test at h ⊢
  convert h using 1
  ext x
  simp only [mem_ofPred_eq, Test.vec, concatenate, ofLp_toLp, Fin.append_left,
    Fin.append_right, toLp_ofLp]
  constructor
  · intro h
    exact ⟨_, h, rfl⟩
  · rintro ⟨_, h, rfl⟩
    exact h

/-- Lemma 2.36 (lem:graph-arc). The secant test with the candidate slope retained. -/
def hasSlope (f : ℝ → ℝ) (x u l : ℝ) : Prop :=
  ∀ ε ∈ Ioi (0 : ℝ), ∃ δ ∈ Ioi (0 : ℝ),
    ∀ y ∈ Icc (0 : ℝ) 1, estimate x u l ε δ y (f y)

/-- Lemma 2.36 (lem:graph-arc). The three quantified variables leave a definable
relation on the coordinates x, l and u in that order. -/
theorem slope_def (S : OMinimal) (f : ℝ → ℝ)
    (hf : S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ f (x 0))) :
    Test S (fun z : Point 3 ↦ hasSlope f (z 0) (z 2) (z 1)) := by
  have hpos := real_range S (convex_Ioi 0)
  have hg := forall_image (by decide : 0 < 5) (by decide : 0 < 2) (tag_def S f hf)
    (estimate_def S)
  have hδ := exists_image (by decide : 0 < 4) one_pos hpos hg
  have hε : Test S (fun z : Point 3 ↦ hasSlope f (z 0) (z 1) (z 2)) :=
    forall_image (by decide : 0 < 3) one_pos hpos hδ
  exact coordinate_test (by decide) (by decide : 0 < 3) hε ![0, 2, 1]

/-- Lemma 2.36 (lem:graph-arc). The slope is the ordinary derivative in the interior.
The radius may always be shrunk to keep the secant inside the closed interval. -/
theorem hasSlope_iff (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (l : ℝ) :
    hasSlope f x (f x) l ↔ HasDerivAt f l x := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro h ε he
    obtain ⟨δ, hd, hg⟩ := h ε he
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds hx)
    refine ⟨min δ r, lt_min hd hr, ?_⟩
    intro y hy hdist
    have hy' : y ∈ Icc (0 : ℝ) 1 :=
      Ioo_subset_Icc_self (hsub (Metric.mem_ball.mpr (lt_min_iff.mp hdist).2))
    exact (estimate_iff f x l y he hd).mp (hg y hy') (mem_compl_singleton_iff.mp hy)
      (lt_min_iff.mp hdist).1
  · intro h ε he
    obtain ⟨δ, hd, hδ⟩ := h ε he
    refine ⟨δ, hd, ?_⟩
    intro y _
    exact (estimate_iff f x _ y he hd).mpr fun hy ↦ hδ (mem_compl_singleton_iff.mpr hy)

#print axioms coordinate_test
#print axioms hasSlope
#print axioms slope_def
#print axioms hasSlope_iff


/-- Lemma 2.36 (lem:graph-arc). Coordinate constraints, including the singleton
conditions at the endpoints. -/
theorem coordinate_range {n : ℕ} (S : OMinimal) (i : Fin n) {I : Set ℝ}
    (hi : Convex ℝ I) : Test S (fun z : Point n ↦ z i ∈ I) := by
  have hn := Nat.zero_lt_of_lt i.isLt
  apply (S.defSet_pos hn _).mpr
  simpa using S.polynomial hn (MvPolynomial.X i) I hi

/-- Lemma 2.36 (lem:graph-arc). Retain the free slope coordinate and impose the
graph condition on the other two coordinates. -/
theorem graph_test (S : OMinimal) (f : ℝ → ℝ)
    (hf : S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ f (x 0))) :
    Test S (fun z : Point 3 ↦ z 0 ∈ Icc (0 : ℝ) 1 ∧ z 2 = f (z 0)) := by
  have he := (Test.cmp S (0 : Fin 5) 3).2.conj (Test.cmp S (2 : Fin 5) 4).2
  have h : Test S (fun z : Point 3 ↦ ∃ t ∈ Icc (0 : ℝ) 1, z 0 = t ∧ z 2 = f t) :=
    exists_image (by decide : 0 < 3) (by decide : 0 < 2) (tag_def S f hf) he
  convert h using 1
  funext z
  apply propext
  constructor
  · exact fun hz ↦ ⟨z 0, hz.1, rfl, hz.2⟩
  · rintro ⟨_, ht, rfl, he'⟩
    exact ⟨ht, he'⟩

/-- Lemma 2.36 (lem:graph-arc). On the interior the derivative is the unique slope
when it exists, and zero otherwise. -/
theorem derivative_value (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (l : ℝ) :
    l = deriv f x ↔ hasSlope f x (f x) l ∨ (¬ regular f x (f x) ∧ l = 0) := by
  rw [hasSlope_iff f hx, regular_iff f hx]
  constructor
  · rintro rfl
    by_cases h : DifferentiableAt ℝ f x
    · exact Or.inl h.hasDerivAt
    · exact Or.inr ⟨h, deriv_zero_of_not_differentiableAt h⟩
  · rintro (hl | ⟨hn, rfl⟩)
    · exact hl.deriv.symm
    · exact (deriv_zero_of_not_differentiableAt hn).symm

/-- Lemma 2.36 (lem:graph-arc). Project away the value u of f at x, leaving
the time and the derivative on the open interval. -/
theorem derivative_on_interior (S : OMinimal) (f : ℝ → ℝ)
    (hf : S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ f (x 0))) :
    Test S (fun z : Point 2 ↦ z 0 ∈ Ioo (0 : ℝ) 1 ∧ z 1 = deriv f (z 0)) := by
  have hr : Test S (fun z : Point 3 ↦ regular f (z 0) (z 2)) :=
    coordinate_test (by decide) (by decide : 0 < 3) (regular_def S f hf) ![0, 2]
  have hz : Test S (fun z : Point 3 ↦ z 1 = 0) :=
    coordinate_range S (1 : Fin 3) (convex_singleton 0)
  have h := (graph_test S f hf).conj ((slope_def S f hf).disj (hr.neg.conj hz))
  have h' : Test S (fun z : Point 2 ↦ ∃ u ∈ (univ : Set ℝ),
      (z 0 ∈ Icc (0 : ℝ) 1 ∧ u = f (z 0)) ∧
        (hasSlope f (z 0) u (z 1) ∨ ¬ regular f (z 0) u ∧ z 1 = 0)) :=
    exists_image (by decide : 0 < 2) one_pos (real_range S convex_univ) h
  convert (coordinate_range S (0 : Fin 2) (convex_Ioo 0 1)).conj h' using 1
  funext z
  apply propext
  constructor
  · rintro ⟨hx, hl⟩
    exact ⟨hx, f (z 0), trivial, ⟨Ioo_subset_Icc_self hx, rfl⟩,
      (derivative_value f hx _).mp hl⟩
  · rintro ⟨hx, _, _, ⟨_, rfl⟩, hl⟩
    exact ⟨hx, (derivative_value f hx _).mpr hl⟩

#print axioms coordinate_range
#print axioms graph_test
#print axioms derivative_value
#print axioms derivative_on_interior


/-- Lemma 2.36 (lem:graph-arc). Graph membership in two scalar coordinates. -/
theorem mem_tag (g : ℝ → ℝ) (I : Set ℝ) (z : Point 2) :
    z ∈ tag g '' I ↔ z 0 ∈ I ∧ z 1 = g (z 0) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, he⟩
    refine ⟨z 0, hx, ?_⟩
    ext i
    fin_cases i
    · rfl
    · exact he.symm

/-- Lemma 2.36 (lem:graph-arc). A definable scalar arc has a definable ambient
derivative restricted to the closed interval. The graph on the interior extends
by two singletons even when values of f outside the interval are arbitrary. -/
theorem deriv_def (S : OMinimal) (f : ℝ → ℝ)
    (hf : S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ f (x 0))) :
    S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ deriv f (x 0)) := by
  have endpoint (a : ℝ) : Test S (fun z : Point 2 ↦ z 0 = a ∧ z 1 = deriv f a) :=
    (coordinate_range S (0 : Fin 2) (convex_singleton a)).conj
      (coordinate_range S (1 : Fin 2) (convex_singleton (deriv f a)))
  have h := (derivative_on_interior S f hf).disj ((endpoint 0).disj (endpoint 1))
  unfold DefScalar DefMap
  rw [image_image]
  change S.DefSet (tag (deriv f) '' Icc (0 : ℝ) 1)
  unfold Test at h
  convert h using 1
  ext z
  rw [mem_tag]
  constructor
  · rintro ⟨⟨ha, hb⟩, hd⟩
    rcases ha.eq_or_lt with ha | ha
    · exact Or.inr (Or.inl ⟨ha.symm, ha.symm ▸ hd⟩)
    rcases hb.eq_or_lt with hb | hb
    · exact Or.inr (Or.inr ⟨hb, hb ▸ hd⟩)
    · exact Or.inl ⟨⟨ha, hb⟩, hd⟩
  · rintro (⟨hi, hd⟩ | ⟨ha, hd⟩ | ⟨hb, hd⟩)
    · exact ⟨Ioo_subset_Icc_self hi, hd⟩
    · rw [ha]
      exact ⟨left_mem_Icc.mpr zero_le_one, hd⟩
    · rw [hb]
      exact ⟨right_mem_Icc.mpr zero_le_one, hd⟩

#print axioms mem_tag
#print axioms deriv_def

end Arc
end DefinableGradient
