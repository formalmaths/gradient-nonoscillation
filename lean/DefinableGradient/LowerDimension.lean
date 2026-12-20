module

public import DefinableGradient.CoverRefine
public import DefinableGradient.GraphLower
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! # Dimension of the image of the rotated graph in Lemma 2.43 -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped NNReal
namespace DefinableGradient.LowerGraph
open OMinimal Formula Minimum Cover

/-- Lemma 2.43 (lem:graph-lower), a closed homogeneous secant inequality
on an open parametrization passes to its derivative in each direction. -/
theorem derivative_projection_bound {r n m : ℕ} {p : Point r → Point n} {V : Set (Point r)}
    (π : Point n →L[ℝ] Point m) {K : ℝ} (ho : IsOpen V) {x : Point r} (hx : x ∈ V)
    (hd : DifferentiableAt ℝ p x)
    (hs : ∀ y ∈ V, ‖p y - p x‖ ≤ K * ‖π (p y - p x)‖) (v : Point r) :
    ‖fderiv ℝ p x v‖ ≤ K * ‖π (fderiv ℝ p x v)‖ := by
  let q (c : ℝ) := c • (p (x + c⁻¹ • v) - p x)
  have hq : Tendsto q atTop (𝓝 (fderiv ℝ p x v)) := hd.hasFDerivAt.lim_real v
  have ht : Tendsto (fun c : ℝ ↦ x + c⁻¹ • v) atTop (𝓝 x) := by
    have hinv : Tendsto (fun c : ℝ ↦ c⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa using (tendsto_const_nhds (x := x)).add (hinv.smul_const v)
  apply le_of_tendsto_of_tendsto hq.norm ((π.continuous.tendsto _ |>.comp hq).norm.const_mul _)
  filter_upwards [ht.eventually (ho.eventually_mem hx)] with c hc
  dsimp only [q, Function.comp_apply]
  rw [map_smul,norm_smul,norm_smul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hs _ hc) (norm_nonneg c)

/-- Lemma 2.43 (lem:graph-lower), the graph of a definable Lipschitz map
has the same coordinate-projection dimension as its domain. -/
theorem dimension_graph {S : OMinimal} {j : ℕ} {q : ℕ+} {E : Set (Point j)}
    {h : Point j → Point q} (hh : S.DefMap E h) (hl : ∃ C, LipschitzWith C h) :
    dimension ((fun x ↦ concatenate x (h x)) '' E) = dimension E := by
  let G := (fun x ↦ concatenate x (h x)) '' E
  let π : Point (j + q.val) →L[ℝ] Point j := select (Fin.castAddEmb q.val)
  have hπ (x : Point j) : π (concatenate x (h x)) = x := fstCoord_concat _ _
  have he : π '' G = E := by
    ext u
    exact ⟨fun ⟨_,⟨x,hx,rfl⟩,he⟩ ↦ (he ▸ hπ x).symm ▸ hx,
      fun hu ↦ ⟨_,⟨u,hu,rfl⟩,hπ u⟩⟩
  have hd : S.DefSet G := hh
  obtain ⟨K,hK⟩ := graph_lip hl
  have hle : dimension (π '' G) ≤ dimension G := dimension_select _
  rw [he] at hle
  refine le_antisymm ?_ hle
  apply sSup_le
  rintro _ ⟨k,i,rfl,hint⟩
  obtain ⟨V,p,ho,hv,hp,ht,hi⟩ := projected_patch hd i hint
  refine parametrized_dimension ho hv (f := π ∘ p) (π.contDiff.comp_contDiffOn hp)
    (fun x hx ↦ he ▸ mem_image_of_mem π (ht hx)) ?_
  intro x hx
  have hdiff := (hp.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds hx)
  have hsec (y : Point k) (hy : y ∈ V) : ‖p y - p x‖ ≤ K * ‖π (p y - p x)‖ := by
    obtain ⟨v,_,hv⟩ := ht hy
    obtain ⟨w,_,hw⟩ := ht hx
    rw [← hv,← hw,map_sub,hπ,hπ]
    exact hK.dist_le_mul v w
  rw [(π.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv]
  intro u v huv
  apply hi x hx
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  have h := derivative_projection_bound π ho hx hdiff hsec (u - v)
  have hz : π (fderiv ℝ p x (u - v)) = 0 := by
    rw [map_sub,map_sub,sub_eq_zero]
    exact huv
  rw [hz,norm_zero,mul_zero] at h
  exact h

/-- Lemma 2.43 (lem:graph-lower), a definable Lipschitz image cannot
increase the coordinate-projection dimension. -/
theorem dimension_image {S : OMinimal} {j : ℕ} {q : ℕ+} {E : Set (Point j)}
    {h : Point j → Point q} (hh : S.DefMap E h) (hl : ∃ C, LipschitzWith C h) :
    dimension (h '' E) ≤ dimension E := by
  let G := (fun x ↦ concatenate x (h x)) '' E
  let π : Point (j + q.val) →L[ℝ] Point q := select (Fin.natAddEmb j)
  have he : π '' G = h '' E := by
    ext u
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,(last_concat _ _).symm⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,last_concat _ _⟩
  rw [← he,← dimension_graph hh hl]
  exact dimension_select _

/-- Lemma 2.43 (lem:graph-lower), full dimension of the parameter space,
including the point. -/
theorem dimension_space (j : ℕ) : dimension (univ : Set (Point j)) = (j : EReal) := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨k,i,rfl,_⟩
    exact_mod_cast (show k ≤ j by simpa using Fintype.card_le_of_embedding i)
  · apply le_sSup
    refine ⟨j,Function.Embedding.refl _,rfl,?_⟩
    change (interior (id '' (univ : Set (Point j)))).Nonempty
    simp

#print axioms derivative_projection_bound
#print axioms dimension_graph
#print axioms dimension_image
#print axioms dimension_space

end DefinableGradient.LowerGraph
