module

public import DefinableGradient.GraphStatements
public import DefinableGradient.BlockRotateRank
public import DefinableGradient.FourthCoordinate
public import DefinableGradient.Frontier
public import DefinableGradient.Extension
import DefinableGradient.DimensionOriginal
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic.Linarith

/-! # The wall associated with a graph of lower dimension -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped NNReal
namespace DefinableGradient
open Formula Minimum OMinimal Time
namespace LowerGraph
variable {S : OMinimal} {j k d : ℕ} {m q : ℕ+}

/-- Lemma 2.43 (lem:graph-lower), definable image by projection of the graph. -/
theorem image_def {U : Set (Point d)} {f : Point d → Point k}
    (hd : 0 < d) (hk : 0 < k) (hf : S.DefMap U f) : S.DefSet (f '' U) := by
  have h : Test S (fun y ↦ ∃ x, x ∈ U ∧ y = f x) :=
    exists_point hk hd (P := fun y x ↦ x ∈ U ∧ y = f x)
      (graph hf (Nat.add_pos_left hk _) hd (second _ _) (first _ _))
  apply iff_test (Q := fun y ↦ y ∈ f '' U) h
  exact fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm

/-- Lemma 2.43 (lem:graph-lower), invert the embedding on its image and
apply Lemma 2.35 to the Lipschitz inverse. -/
theorem retraction (hd : 0 < d) {E : Set (Point m)} (he : E.Nonempty)
    {γ : Point m → Point d} (hg : S.DefMap E γ) (hi : InjOn γ E)
    (hl : ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ E, ∀ b ∈ E, dist a b ≤ C * dist (γ a) (γ b)) :
    ∃ T : Point d → Point m, S.DefMap univ T ∧ (∃ K, LipschitzWith K T) ∧
      ∀ u ∈ E, T (γ u) = u := by
  let f := Function.invFunOn γ E
  have hleft : LeftInvOn f γ E := hi.leftInvOn_invFunOn
  have hdef : S.DefMap (γ '' E) f := by
    apply map_of_test
    apply iff_test (graph hg (Nat.add_pos_left hd _) m.pos (second _ _) (first _ _))
    intro t
    constructor
    · rintro ⟨hx, he'⟩
      exact ⟨⟨_, hx, he'.symm⟩, by rw [he', hleft hx]⟩
    · rintro ⟨⟨u, hu, he'⟩, hx⟩
      rw [← he', hleft hu] at hx
      rw [hx, ← he']
      exact ⟨hu, rfl⟩
  obtain ⟨C, hc, hdist⟩ := hl
  have hLip : LipschitzOnWith ⟨C, hc⟩ f (γ '' E) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hleft hx, hleft hy]
    exact hdist _ hx _ hy
  obtain ⟨T, hT, hL, heq⟩ := Extension.graph_extension S d m (γ '' E) (he.image γ)
    (image_def m.pos hd hg) f hdef ⟨_, hLip⟩
  exact ⟨T, hT, hL, fun _ hu ↦ (heq (mem_image_of_mem γ hu)).trans (hleft hu)⟩

/-- Lemma 2.43 (lem:graph-lower), the graph parametrization is Lipschitz. -/
theorem graph_lip {h : Point j → Point q} (hl : ∃ C, LipschitzWith C h) :
    ∃ C, LipschitzWith C (fun u ↦ concatenate u (h u)) := by
  obtain ⟨K, hk⟩ := hl
  refine ⟨1 + K, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  simp only [dist_eq_norm, Fourth.cat_sub, NNReal.coe_add, NNReal.coe_one]
  have hdist := hk.dist_le_mul u v
  rw [dist_eq_norm, dist_eq_norm] at hdist
  apply le_of_sq_le_sq _ (by positivity)
  rw [Fourth.norm_cat]
  have hq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hdist
  nlinarith [mul_nonneg K.coe_nonneg (sq_nonneg ‖u - v‖)]

/-- Lemma 2.43 (lem:graph-lower), a Lipschitz image from dimension j
has empty interior when j < m. This uses Hausdorff dimension only for
the inequality, then the original coordinate-projection dimension. -/
theorem image_small {f : Point j → Point m} (hj : j < m.val)
    {K : ℝ≥0} (hl : LipschitzWith K f) : dimension (range f) < (m.val : EReal) := by
  apply Boundary.small_of_interior
  by_contra hn
  have hh := hl.dimH_range_le
  rw [Real.dimH_of_nonempty_interior (ne_empty_iff_nonempty.mp hn),
    Real.dimH_univ_eq_finrank] at hh
  simp only [Point, finrank_euclideanSpace_fin] at hh
  exact hj.not_ge (by exact_mod_cast hh)

/-- Lemma 2.43 (lem:graph-lower), H is the closure of the extended
inverse applied to the rotated graph. -/
theorem wall (hj : j < m.val) (R : Point (j + q.val) ≃ₗᵢ[ℝ] Point (j + q.val))
    {h : Point j → Point q} (hh : S.DefMap univ h) (hl : ∃ C, LipschitzWith C h)
    {T : Point (j + q.val) → Point m} (ht : S.DefMap univ T) {K : ℝ≥0} (hk : LipschitzWith K T) :
    IsWall S (closure (range (fun u ↦ T (R.symm (concatenate u (h u)))))) := by
  let G := R.symm '' (fun u ↦ concatenate u (h u)) '' univ
  have hd : S.DefSet G := rotate_defSet hh R.symm
  have hd' : S.DefMap G T :=
    map_of_test (((first _ _).mem (Nat.add_pos_left (Nat.add_pos_right j q.pos) _)
      (Nat.add_pos_right j q.pos) hd).conj
      (iff_test (graph ht (Nat.add_pos_left (Nat.add_pos_right j q.pos) _)
        (Nat.add_pos_right j q.pos) (first _ _) (second _ _)) fun _ ↦ and_iff_right (mem_univ _)))
  have he : T '' G = range (fun u ↦ T (R.symm (concatenate u (h u)))) := by
    unfold G
    rw [image_image, image_image, image_univ]
  have hS := image_def (Nat.add_pos_right j q.pos) m.pos hd'
  rw [he] at hS
  refine ⟨(range_nonempty _).mono subset_closure, isClosed_closure, OMinimal.closure_def hS, ?_⟩
  rw [(Boundary.dimension_original S _ _ hS).2]
  obtain ⟨L, hL⟩ := graph_lip hl
  exact image_small hj (hk.comp (R.symm.lipschitzWith.comp hL))

#print axioms retraction
#print axioms image_small
#print axioms wall
end LowerGraph
end DefinableGradient
