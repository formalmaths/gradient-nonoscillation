module

public import DefinableGradient.BandCellsRefined

/-! # The endpoint, section and trace arrays including empty arrays -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart Cover

open WithLp

variable {S : OMinimal} {d r k : ℕ} {V : Set (Point d)}

/-- Lemma 3.24 (lem:band-cells, it:parameter-data). Assemble definable
coordinates on V into an array. The domain test is kept separately so
a list of length zero has exactly the required graph. -/
theorem array_def (hd : 0 < d) (hv : S.DefSet V) {a : Point d → Point r}
    (ha : ∀ i, S.DefScalar V (fun x ↦ a x i)) : S.DefMap V a := by
  have hn := Nat.add_pos_left hd r
  apply map_of_test
  have h := Test.all _ (fun i ↦ scalar (ha i) hn hd (first d r) (second d r i))
  apply iff_test (((first d r).mem hn hd hv).conj h)
  exact fun _ ↦ and_congr_right fun hx ↦
    ⟨fun hs ↦ PiLp.ext fun i ↦ (hs i).2,fun he i ↦ ⟨hx,congrArg (fun y : Point r ↦ y i) he⟩⟩

/-- Lemma 3.24 (lem:band-cells). The flattened r by k matrix of
trace values in the order used by BandCellsStatement. -/
theorem traces_def (hd : 0 < d) (hk : 0 < k) (hv : S.DefSet V)
    {l : Fin r → Point d → Point k} (hl : ∀ i, S.DefMap V (l i)) :
    S.DefMap V (fun x ↦ flatten (fun i ↦ (l i x).ofLp)) := by
  apply array_def hd hv
  intro i
  exact RankAux.coord_def hd hk (hl (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2

/-- Lemma 3.24 (lem:band-cells). Read off definability of the tuple
on the original parameter pairs instead of the concatenated domain. -/
theorem pair_graph {p m : ℕ} {W : Set (Point p × Point m)}
    {a : Point (p + m) → Point r} (ha : S.DefMap (joint '' W) a) :
    S.DefSet ((fun z ↦ concatenate (joint z) (a (joint z))) '' W) := by
  unfold DefMap at ha
  rwa [image_image] at ha

/-- Lemma 3.24 (lem:band-cells). Fix the parameter and apply the
chain rule to each component of the arrays, including the endpoints. -/
theorem slice_regular {p m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set (Point p × Point m)} {a : Point (p + m) → E} (t : Point p)
    (ha : ContDiffOn ℝ 2 a (joint '' W)) {B : Set (Point m)} (hs : ∀ y ∈ B, (t, y) ∈ W) :
    ContDiffOn ℝ 2 (fun y ↦ a (concatenate t y)) B :=
  ha.comp ((unpack p m).symm.contDiff.comp
    (contDiff_const.prodMk contDiff_id)).contDiffOn (fun y hy ↦ mem_image_of_mem joint (hs y hy))

#print axioms array_def
#print axioms traces_def
#print axioms pair_graph
#print axioms slice_regular

end DefinableGradient.Levels.BandCells
