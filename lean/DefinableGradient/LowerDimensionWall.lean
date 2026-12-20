module

public import DefinableGradient.LowerDimension
import DefinableGradient.DimensionOriginal

/-! # Dimension and distance for the wall used by Lemma 2.43 -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped NNReal
namespace DefinableGradient.LowerGraph
open OMinimal Formula Minimum Cover

variable {S : OMinimal} {j : ℕ} {m q : ℕ+}
  (R : Point (j + q.val) ≃ₗᵢ[ℝ] Point (j + q.val))
  {h : Point j → Point q} {T : Point (j + q.val) → Point m}

/-- Lemma 2.43 (lem:graph-lower). Apply the definable
dimension results to the rotated graph and its image under the extension,
then use preservation of dimension by closure. -/
theorem wall_dimensions (hj : j < m.val)
    (hh : S.DefMap univ h) (hl : ∃ L, LipschitzWith L h)
    (ht : S.DefMap univ T) {K : ℝ≥0} (hk : LipschitzWith K T) :
    let G := R.symm '' ((fun u ↦ concatenate u (h u)) '' univ)
    let H := closure (T '' G)
    dimension H = dimension (T '' G) ∧ dimension (T '' G) ≤ dimension G ∧
      dimension G = (j : EReal) ∧ (j : EReal) < (m.val : EReal) ∧ IsWall S H := by
  intro G H
  have hdG : S.DefSet G := rotate_defSet hh R.symm
  have hfT : S.DefMap G T :=
    S.defMap_subset (Nat.add_pos_right j q.pos) m.pos ht hdG (subset_univ _)
  have him := image_def (Nat.add_pos_right j q.pos) m.pos hfT
  have hdim := (Boundary.dimension_original S m _ him).2
  have hle := dimension_image hfT ⟨K,hk⟩
  have hg : dimension G = (j : EReal) := calc
    dimension G = dimension ((fun u ↦ concatenate u (h u)) '' univ) :=
      dimension_rotate (show S.DefSet _ from hh) R.symm
    _ = dimension (univ : Set (Point j)) := dimension_graph hh hl
    _ = (j : EReal) := dimension_space j
  have hlt : (j : EReal) < (m.val : EReal) := by exact_mod_cast hj
  have hne : G.Nonempty := (univ_nonempty.image _).image _
  exact ⟨hdim,hle,hg,hlt,(hne.image T).mono subset_closure,isClosed_closure,
    OMinimal.closure_def him,hdim.trans_le hle |>.trans_lt (hg.trans_lt hlt)⟩

/-- Lemma 2.43 (lem:graph-lower), eq:graph-distance. Keeping the middle
distance to G gives both inequalities in the order of the manuscript. -/
theorem wall_distances {Z : Point (j + q.val) → Point q}
    (hz : ∀ x u v, SplitCoords (R x) u v → Z x = v - h u)
    {K : ℝ} (hK : 1 ≤ K)
    (ht : ∀ z z', dist (T z) (T z') ≤ K * dist z z') (x : Point (j + q.val)) :
    let G := R.symm '' ((fun u ↦ concatenate u (h u)) '' univ)
    let H := closure (T '' G)
    Metric.infDist x G ≤ ‖Z x‖ ∧ K⁻¹ * Metric.infDist (T x) H ≤ Metric.infDist x G := by
  intro G H
  let u := fstCoord j q.val (R x)
  let v := last j q.val (R x)
  let z := R.symm (concatenate u (h u))
  have hmem : z ∈ G := mem_image_of_mem _ (mem_image_of_mem _ (mem_univ u))
  have he : dist x z = ‖Z x‖ := by
    rw [← R.isometry.dist_eq x z, dist_eq_norm, coords R hz]
    have h : R x - R z = concatenate (u - u) (v - h u) := by
      rw [← Fourth.cat_sub, show concatenate u v = R x from split_coords _]
      simp [z]
    rw [h,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),Fourth.norm_cat,sub_self,
      norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  refine ⟨(Metric.infDist_le_dist_of_mem hmem).trans_eq he,(Metric.le_infDist ⟨z,hmem⟩).mpr ?_⟩
  intro y hy
  rw [inv_mul_le_iff₀ (zero_lt_one.trans_le hK)]
  exact (Metric.infDist_le_dist_of_mem (subset_closure (mem_image_of_mem T hy))).trans (ht x y)

#print axioms wall_dimensions
#print axioms wall_distances
end DefinableGradient.LowerGraph
