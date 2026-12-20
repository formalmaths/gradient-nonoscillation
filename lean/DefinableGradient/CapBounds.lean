module

public import DefinableGradient.Comparison

/-!
# Nonnegative quantities on a spherical cap

The actual derivative cost in Setting 5.1 uses the pullback metric and
the square of the reciprocal scale. The maxima in Settings 5.7 and 5.11
are over finite nonempty sets.
-/

@[expose] public section
noncomputable section
open Set WithLp
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace DefinableGradient.Bands
open NormalChart Polar

/-- Settings 2.50 (set:normal) and 5.1 (set:cap). The pullback of the
ambient positive metric has a nonnegative quadratic form. -/
theorem pullback_nonneg (C : Normal) {u : Point C.m} (hu : u ∈ C.U) (w : Point C.m) :
    0 ≤ ⟪w, Matrix.toEuclideanLin (C.g u) w⟫ := by
  have hM := (C.flow.metric _ (C.position.1 hu)).2
  have hg : (C.g u).PosSemidef := by
    rw [C.metric _ hu]
    have hp := hM.posSemidef.conjTranspose_mul_mul_same (jacobian C.P u)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hp
    exact hp
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact hg.dotProduct_mulVec_nonneg w.ofLp

/-- Setting 4.6 (set:sphere). Decompose a polar tangent vector into its
base coordinates and last scalar, including a zero-dimensional base. -/
theorem split_polar {m : ℕ} (v : Point (m + 1)) :
    concatenate (Lift.base v) (singletonCoord (Lift.last v)) = v := by
  ext i
  cases i using Fin.addCases with
  | left j => exact Fin.append_left _ _ j
  | right j =>
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact Fin.append_right _ _ _

/-- Setting 4.6 (set:sphere). The radial component contributes its square. -/
theorem polar_inner {m : ℕ} (w u : Point m) (s : ℝ) :
    ⟪concatenate w (singletonCoord s), concatenate u (singletonCoord s)⟫ =
      ⟪w, u⟫ + s^2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_add, concatenate, singletonCoord, Fin.append_left,
    Fin.append_right, pow_two]

/-- Setting 5.1 (set:cap). Nonnegativity of the polar metric quadratic form. -/
theorem CapData.metric_nonneg (D : CapData) {y : Point (D.C.m + 1)}
    (hy : y ∈ D.C.polarDomain) (v : Point (D.C.m + 1)) :
    0 ≤ ⟪v, Matrix.toEuclideanLin (D.L.gbar y) v⟫ := by
  rw [← split_polar v, D.L.metric y hy, polar_inner]
  exact add_nonneg (pullback_nonneg D.C.toNormal hy.1 _) (sq_nonneg _)

/-- Setting 5.1 (set:cap), equation cap-metric, for arbitrary trial vectors. -/
theorem CapData.cost_nonneg (D : CapData) {y : Point (D.C.m + 1)}
    (hy : y ∈ D.C.polarDomain) (v : Point (D.C.m + 1)) (p : Point D.C.k) :
    0 ≤ D.cost y v p := by
  have ha : 0 < D.L.a y := (D.L.radius y hy).symm ▸ hy.2
  exact add_nonneg (D.metric_nonneg hy v)
    (mul_nonneg (zpow_nonneg ha.le _) (sq_nonneg _))

/-- Setting 5.1 (set:cap), the actual derivative cost has the required
nonnegative range on the physical sphere. -/
theorem CapData.mass_nonneg (D : CapData) {y : Point (D.C.m + 1)} {z : Point D.C.k}
    (h : (y, z) ∈ sphere D.C) : 0 ≤ D.mass y z :=
  D.cost_nonneg h.1.1 _ _

/-- Setting 5.7 (set:cap-sections), equation cap-derivatives. The first norm
is present even if the index set of interior sections is empty. -/
theorem Sections.Γ_nonneg (B : Sections) {y : Point (B.C.m + 1)} (_hy : y ∈ B.O)
    {s : ℝ} (_hs : s ∈ Ioo 0 B.radius) (v : Point (B.C.m + 1)) :
    0 ≤ B.Γ y s v := by
  let pr := OMinimal.fstCoord B.C.m 1
  refine (norm_nonneg (fderiv ℝ B.C.N (pr y) (pr v))).trans (le_csSup ?_ ?_)
  · apply Set.Finite.bddAbove
    apply Set.Finite.union
    · apply Set.Finite.union
      · exact ((finite_singleton _).insert _).insert _
      · exact ((finite_singleton _).insert _).image _
    · exact B.finite.image _
  · exact Or.inl (Or.inl (mem_insert _ _))

/-- Setting 5.11 (set:cap-comparison), the maximum of the absolute ratios
is nonnegative, since there are m+1 comparison rows. -/
theorem ComparisonData.ratio_nonneg (D : ComparisonData)
    {y : Point (D.C.m + 1)} (_hy : y ∈ D.U) {s : ℝ} (_hs : s ∈ Ioo 0 D.radius) :
    0 ≤ D.ratio y s := by
  exact (abs_nonneg (D.φ 0 y s)).trans
    (le_csSup (finite_range _).bddAbove (mem_range_self 0))

#print axioms pullback_nonneg
#print axioms split_polar
#print axioms polar_inner
#print axioms CapData.metric_nonneg
#print axioms CapData.cost_nonneg
#print axioms CapData.mass_nonneg
#print axioms Sections.Γ_nonneg
#print axioms ComparisonData.ratio_nonneg

end DefinableGradient.Bands
