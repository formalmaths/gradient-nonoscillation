module

public import DefinableGradient.DiskMetricWeight

/-! # The four blocks of the source observation -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored) {i : ℕ+} {E : Set (Point C.m)} {f : Point C.m → Point i}

/-- Lemma 3.16 (lem:disk-metric, eq:disk:source), the rectangular
Jacobian of the graph, in row order. -/
theorem graph_data (hE : E ∈ C.family) :
    let J := flatten ∘ jacobian C.P
    Bornology.IsBounded (J '' E) ∧ C.S.DefMap E J ∧ ContDiffOn ℝ 2 J E := by
  have h := Foot.graph_regular C.toDisk
  have hd := RankAux.jacobian_def (dim C.m C.k).pos C.base.1
    (Barrier.NoReturn.position C.toNormal).2 (h.1.of_le (by norm_num))
  refine ⟨?_,C.S.defMap_subset C.positiveDim (Nat.mul_pos (dim C.m C.k).pos C.positiveDim)
    hd hE.2.1 hE.1,FrameSmooth.pack_regular (j := 2) (h.2.mono hE.1)⟩
  obtain ⟨K,hK⟩ := C.graph.2.2
  apply FrameSmooth.pack_bounded (C := 1 + K)
  intro u hu
  rw [FrameSmooth.jac_norm]
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  filter_upwards [C.base.1.mem_nhds (hE.1 hu)] with x hx
  have hh := hK.dist_le_mul x hx u (hE.1 hu)
  rw [dist_eq_norm,dist_eq_norm] at hh
  rw [C.position.2 x hx,C.position.2 u (hE.1 hu)]
  change ‖concatenate x (C.h x) - concatenate u (C.h u)‖ ≤ (1 + K) * ‖x - u‖
  rw [Fourth.cat_sub,add_mul,one_mul]
  refine le_trans ?_ (add_le_add le_rfl hh)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),Fourth.norm_cat,add_sq]
  linarith only [show 0 ≤ 2 * ‖x-u‖ * ‖C.h x - C.h u‖ by positivity]

/-- Lemma 3.16 (lem:disk-metric, eq:disk:source), the length i+dm+2m
with right-associated sums. -/
def length (i : ℕ+) : ℕ+ :=
  ⟨i.val + ((dim C.m C.k).val * C.m + (C.m + C.m)),Nat.add_pos_left i.pos _⟩

/-- Lemma 3.16 (lem:disk-metric, eq:disk:source), the observation j,
with the rows of DP between the selected function and the gradient. -/
def observation (f : Point C.m → Point i) (y : Point C.m) : Point (length C i) :=
  concatenate (f y) (concatenate (flatten (jacobian C.P y))
    (concatenate (gradient C.a y) (radial C y)))

/-- Lemma 3.16 (lem:disk-metric, eq:disk:source), boundedness,
definability and regularity on the same selected open set E. -/
theorem observation_data (hE : E ∈ C.family)
    (hf : Bornology.IsBounded (f '' E) ∧ C.S.DefMap E f ∧ ContDiffOn ℝ 2 f E)
    (hg : ∀ y ∈ E, ‖gradient C.a y‖ ≤ 1) :
    Bornology.IsBounded (observation C f '' E) ∧ C.S.DefMap E (observation C f) ∧
      ContDiffOn ℝ 2 (observation C f) E := by
  have hd := gradient_def C.S (n := ⟨C.m,C.positiveDim⟩) C.base.1
    (C.width.1.of_le (by norm_num)) C.width.2.2
  have hb : Bornology.IsBounded (gradient C.a '' E) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hg y hy
  have h := C.S.defMap_subset C.positiveDim C.positiveDim hd hE.2.1 hE.1
  exact concat_data C.positiveDim hf (concat_data C.positiveDim (graph_data C hE)
    (concat_data C.positiveDim ⟨hb,h,(Foot.grad_regular C.toDisk).mono hE.1⟩ (radial_data C hE)))

#print axioms graph_data
#print axioms length
#print axioms observation
#print axioms observation_data

end DefinableGradient.NormalChart.DiskMetric
