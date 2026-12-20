module

public import DefinableGradient.EnergyBandsEncoding

/-! # The traces and selected triple at zero parameter -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.EnergyBands
open Matrix OMinimal Formula Minimum NormalChart BandCells

variable (C : Profile) {V : Set (Point C.m)} {a c : Point C.m → ℝ}
  {l u : Point C.m → Point C.k} {ε : Point C.k} {B : Set (Point C.m × ℝ)}

/-- Lemma 3.25 (lem:bands, eq:band-cover). Extract a definable trace
from a flattened array. No positive row count is assumed. -/
theorem trace_row {r : ℕ} (hv : C.S.DefSet V) {h : Point C.m → Fin r → Point C.k}
    (hh : C.S.DefMap V (fun x ↦ flatten (fun i ↦ (h x i).ofLp))) (i : Fin r) :
    C.S.DefMap V (fun y ↦ h y i) := by
  apply array_def C.m.pos hv
  intro j
  have hr := Nat.zero_lt_of_lt i.isLt
  have he := RankAux.coord_def C.m.pos (Nat.mul_pos hr C.k.pos) hh (finProdFinEquiv (i,j))
  simpa only [flatten,WithLp.ofLp_toLp,Equiv.symm_apply_apply] using he

/-- Lemma 3.25 (lem:bands, eq:band-cover). Recover C² regularity of
the actual product-valued triple from its Euclidean coordinates. -/
theorem triple_regular {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} {z : X → Point C.m × ℝ}
    (hc : ContDiffOn ℝ 2 (fun x ↦ data C (0, z x)) D) :
    ContDiffOn ℝ 2 (C.f ∘ z) D := by
  apply ((Choice.coordinates C.m C.k).contDiff.comp_contDiffOn hc).congr
  intro x _
  exact (Choice.read_triple _).symm

/-- Lemma 3.25 (lem:bands). The disjoint family over the unique
parameter is obtained by taking the given slices at zero. -/
theorem zero_slices {G : Set (Set (Point 1 × Point C.m))} (hf : G.Finite)
    (hp : G.Pairwise Disjoint)
    (hd : dimension (C.U \ ⋃ W ∈ G, slice (p := 1) C.U W 0) < (C.m.val : EReal)) :
    let F := (fun W ↦ slice (p := 1) C.U W 0) '' G
    F.Finite ∧ dimension (C.U \ ⋃₀ F) < (C.m.val : EReal) ∧ F.Pairwise Disjoint := by
  refine ⟨hf.image _,?_,?_⟩
  · erw [sUnion_image]
    exact hd
  · rintro _ ⟨W,hw,rfl⟩ _ ⟨T,ht,rfl⟩ hne
    apply disjoint_left.mpr
    intro y hy hy'
    exact disjoint_left.mp (hp hw ht fun h ↦ hne (by rw [h])) hy.2 hy'.2

#print axioms trace_row
#print axioms triple_regular
#print axioms zero_slices

end DefinableGradient.Levels.EnergyBands
