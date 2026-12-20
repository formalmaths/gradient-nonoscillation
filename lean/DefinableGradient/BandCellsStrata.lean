module

public import DefinableGradient.BandCellsPieces
public import DefinableGradient.FrameSmooth

/-! # Regularity over the exceptional set of a definable map -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart Cover

variable {S : OMinimal} {d n : ℕ}

/-- Lemma 3.24 (lem:band-cells). In the proof of the cited smooth
decomposition theorem, transport smoothness of the restriction along
a graph back to that graph using its linear coordinate projection. -/
theorem smooth_on_graph {f : Point (d + 1) → Point n}
    (R : Point (d + 1) ≃ₗᵢ[ℝ] Point (d + 1)) (g : Point d → Point 1)
    {V : Set (Point d)}
    (hf : ContDiffOn ℝ 2 (fun u ↦ f (R.symm (concatenate u (g u)))) V) :
    ContDiffOn ℝ 2 f (R.symm '' ((fun u ↦ concatenate u (g u)) '' V)) := by
  let π := fun x ↦ fstCoord d 1 (R x)
  have hp : ContDiff ℝ 2 π := (unpack d 1).contDiff.fst.comp R.contDiff
  have he (u) : π (R.symm (concatenate u (g u))) = u := by
    simp only [π,R.apply_symm_apply,fstCoord_concat]
  apply (hf.comp hp.contDiffOn _).congr
  · rintro _ ⟨_,⟨u,_,rfl⟩,rfl⟩
    rw [Function.comp_apply,he]
  · rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    rwa [he]

/-- Lemma 3.24 (lem:band-cells). A definable exceptional set of empty
interior is covered by finitely many graphs on one fewer variable by
Lemma 2.37. Only the definability and the covering property are used. -/
theorem exceptional_graphs {E : Set (Point (d + 1))} (he : S.DefSet E)
    (hi : interior E = ∅) :
    ∃ (p : ℕ+) (R : Fin p → Point (d + 1) ≃ₗᵢ[ℝ] Point (d + 1))
      (g : Fin p → Point d → Point 1), (∀ i, S.DefMap univ (g i)) ∧
      ∀ x ∈ E, ∃ i u, R i x = concatenate u (g i u) := by
  have H := graph_cover_original S ⟨d + 1,Nat.succ_pos d⟩ d E he (dim_of_empty hi) (Nat.lt_succ_self _)
  let P := fun k ↦ ∃ (p : ℕ+) (R : Fin p → Point (d + 1) ≃ₗᵢ[ℝ] Point (d + 1))
    (g : Fin p → Point d → Point k),
      (∀ i, S.DefMap univ (g i) ∧ ∃ K, LipschitzWith K (g i)) ∧
      ∀ x ∈ E, ∃ i u, SplitCoords (R i x) u (g i u)
  obtain ⟨p,R,g,hg,hc⟩ := (congrArg P (show d + 1 - d = 1 by omega)).mp H
  refine ⟨p,R,g,fun i ↦ (hg i).1,?_⟩
  intro x hx
  obtain ⟨i,u,_,hu⟩ := hc x hx
  exact ⟨i,u,PiLp.ext fun j ↦ hu j j rfl⟩

#print axioms smooth_on_graph
#print axioms exceptional_graphs

end DefinableGradient.Levels.BandCells
