module

public import DefinableGradient.CoverVertical
public import DefinableGradient.CoverWhitney
public import DefinableGradient.CoverProjection
public import DefinableGradient.SliceCoordinates

/-! # From local vertical inverse bounds to graph pieces -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Cover
open OMinimal

/-- Lemma 2.37 (pre:cover). Pull back the local inverse estimate
to a continuous section, then retain only the last coordinate. -/
theorem vertical_section {m : ℕ} {T : Set (Point (m + 1))} {K : ℝ}
    (ht : ∀ z ∈ T, LocalVertical T K z) {f : Point m → ℝ} {D : Set (Point m)}
    (hc : ContinuousOn f D) (hD : ∀ x ∈ D, concatenate x (singletonCoord (f x)) ∈ T) :
    LocalBound D f K := by
  let φ := fun x ↦ concatenate x (singletonCoord (f x))
  have hm : MapsTo φ D T := hD
  have hφ : ContinuousOn φ D :=
    (splitHomeo m).continuous.comp_continuousOn (continuousOn_id.prodMk hc)
  intro x hx
  have hp := (hφ x hx).tendsto_nhdsWithin hm
  filter_upwards [hp.eventually (ht _ (hm hx))] with y hy
  unfold φ at hy
  rw [Fourth.cat_sub, fstCoord_concat] at hy
  refine le_trans ?_ hy
  have he : ‖singletonCoord (f y) - singletonCoord (f x)‖ ^ 2 = |f y - f x| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
    rfl
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Fourth.norm_cat, he]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Lemma 2.37 (pre:cover). The uniform estimate on the base turns
the definable section into a piece with a Lipschitz inverse projection.
The graph itself is definable by the scalar definability hypothesis. -/
theorem section_projection {m : ℕ} (S : OMinimal) {D : Set (Point m)}
    (_hd : S.DefSet D) (hw : Whitney D) {f : Point m → ℝ} (hf : S.DefScalar D f)
    {K : ℝ} (hk : 0 ≤ K) (hl : LocalBound D f K) :
    ProjectionPieces S (Nat.lt_succ_self m)
      ((fun x ↦ concatenate x (singletonCoord (f x))) '' D) := by
  let G := (fun x ↦ concatenate x (singletonCoord (f x))) '' D
  obtain ⟨C, hC, h⟩ := hw K hk
  refine ⟨{G}, finite_singleton _, fun _ ht ↦ ⟨G, rfl, ht⟩, ?_⟩
  rintro W (rfl : W = G)
  refine ⟨hf, LinearIsometryEquiv.refl ℝ _, 1 + C, add_nonneg zero_le_one hC, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  change _ ≤ (1 + C) * ‖fstCoord m 1
    (concatenate x (singletonCoord (f x)) - concatenate y (singletonCoord (f y)))‖
  have hh := graph_pair (h f hl x hx y hy)
  rw [Fourth.cat_sub, fstCoord_concat]
  rwa [Fourth.cat_sub] at hh

#print axioms vertical_section
#print axioms section_projection
end DefinableGradient.Cover
