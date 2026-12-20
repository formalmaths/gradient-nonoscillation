module

public import DefinableGradient.Observations
public import DefinableGradient.BandCellsStripTopology
public import DefinableGradient.CoverPatch
import Mathlib.Tactic.Linarith

/-! # Linear charts for the cells of a cylindrical decomposition -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations.Pieces
open Matrix OMinimal Formula Minimum NormalChart Blocks

open Levels.BandCells ScalarCounts Cover

variable {m n p : ℕ} {V : Set (Point m)} {B : Set (Point n)}
    {π : Point n →L[ℝ] Point m} {ψ : Point m → Point n}
    {h : Fin p → Point n → ℝ}

/-- Lemma 8.4 (lem:obs-pieces), the section case of the cited
cylindrical decomposition. Forget the last coordinate, and restore
it with the section function on the open parameter set. -/
theorem section_chart (ho : IsOpen V) (hc : ContDiffOn ℝ 1 ψ V)
    (hp : MapsTo π B V) (hs : MapsTo ψ V B)
    (hl : LeftInvOn ψ π B) (hr : LeftInvOn π ψ V)
    (hh : ∀ i, ContDiffOn ℝ 2 (h i) B) (i : Fin p) :
    ∃ k : ℕ, ∃ U : Set (Point k), ∃ P : Point (n + 1) →L[ℝ] Point k, ∃ g : Point k → Point (n + 1),
      IsOpen U ∧ ContDiffOn ℝ 1 g U ∧ MapsTo P (stackSection B h i) U ∧
      MapsTo g U (stackSection B h i) ∧ LeftInvOn g P (stackSection B h i) ∧
        LeftInvOn P g U := by
  let F := (ContinuousLinearMap.fst ℝ (Point n) ℝ).comp (patchSplit n).toContinuousLinearMap
  let P := π.comp F
  let g := fun z ↦ (patchSplit n).symm (ψ z, h i (ψ z))
  refine ⟨m, V, P, g, ho, ?_, ?_, ?_, ?_, ?_⟩
  · exact (patchSplit n).symm.contDiff.comp_contDiffOn
      (hc.prodMk (((hh i).of_le (by norm_num)).comp hc hs))
  · exact fun _ hz ↦ hp (in_section.mp hz).1
  · exact fun z hz ↦ ⟨ψ z, hs hz, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    change (patchSplit n).symm (ψ (π (fstCoord n 1 _)), h i (ψ (π (fstCoord n 1 _)))) = _
    rw [fstCoord_concat, hl hx]
    rfl
  · intro z hz
    change π (fstCoord n 1 (concatenate (ψ z) (singletonCoord (h i (ψ z))))) = z
    rw [fstCoord_concat, hr hz]

/-- Lemma 8.4 (lem:obs-pieces), the strip case. Keep the last
coordinate. The projected strip is open even when one or both of
the height inequalities are absent. -/
theorem strip_chart (ho : IsOpen V) (hc : ContDiffOn ℝ 1 ψ V)
    (hp : MapsTo π B V) (hs : MapsTo ψ V B)
    (hl : LeftInvOn ψ π B) (hr : LeftInvOn π ψ V)
    (hh : ∀ i, ContDiffOn ℝ 2 (h i) B) (i : Fin (p + 1)) :
    ∃ k : ℕ, ∃ U : Set (Point k), ∃ P : Point (n + 1) →L[ℝ] Point k, ∃ g : Point k → Point (n + 1),
      IsOpen U ∧ ContDiffOn ℝ 1 g U ∧ MapsTo P (stackBand B h i) U ∧
      MapsTo g U (stackBand B h i) ∧ LeftInvOn g P (stackBand B h i) ∧
        LeftInvOn P g U := by
  let F := ContinuousLinearMap.fst ℝ (Point n) ℝ
  let G := ContinuousLinearMap.snd ℝ (Point n) ℝ
  let P := (patchSplit m).symm.toContinuousLinearMap.comp
    (((π.comp F).prod G).comp (patchSplit n).toContinuousLinearMap)
  let g := fun z ↦ (patchSplit n).symm (ψ ((patchSplit m) z).1, ((patchSplit m) z).2)
  let U := stackBand V (fun j ↦ h j ∘ ψ) i
  have hP (x : Point n) (t : ℝ) : P ((patchSplit n).symm (x,t)) = (patchSplit m).symm (π x,t) := by
    let z := (patchSplit n).symm (x,t)
    change (patchSplit m).symm (π ((patchSplit n) z).1, ((patchSplit n) z).2) = _
    unfold z
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hg (x : Point m) (t : ℝ) : g ((patchSplit m).symm (x,t)) = (patchSplit n).symm (ψ x,t) := by
    simp only [g, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨m + 1, U, P, g, open_strip ho
    (fun j ↦ (hh j).continuousOn.comp hc.continuousOn hs) i, ?_, ?_, ?_, ?_, ?_⟩
  · have hm : MapsTo (fun z ↦ ((patchSplit m) z).1) U V := fun _ hz ↦ (in_strip.mp hz).1
    exact (patchSplit n).symm.contDiff.comp_contDiffOn
      ((hc.comp (patchSplit m).contDiff.fst.contDiffOn hm).prodMk
        (patchSplit m).contDiff.snd.contDiffOn)
  · rintro _ ⟨x, hx, t, ht, rfl⟩
    erw [hP]
    exact ⟨π x, hp hx, t, by simpa only [InBand, Function.comp_apply, hl hx] using! ht, rfl⟩
  · rintro _ ⟨x, hx, t, ht, rfl⟩
    erw [hg]
    exact ⟨ψ x, hs hx, t, ht, rfl⟩
  · rintro _ ⟨x, hx, t, ht, rfl⟩
    erw [hP, hg, hl hx]
    rfl
  · rintro _ ⟨x, hx, t, ht, rfl⟩
    erw [hg, hP, hr hx]
    rfl

/-- Lemma 8.4 (lem:obs-pieces), the chart assertion in the first
line of the original proof, including a zero-dimensional open base. -/
theorem cell_chart {S : OMinimal} (hb : Cylinder S B) :
    ∃ k : ℕ, ∃ U : Set (Point k), ∃ P : Point n →L[ℝ] Point k, ∃ g : Point k → Point n,
      IsOpen U ∧ ContDiffOn ℝ 1 g U ∧ MapsTo P B U ∧
      MapsTo g U B ∧ LeftInvOn g P B ∧
        LeftInvOn P g U := by
  induction hb with
  | point => exact ⟨0, univ, ContinuousLinearMap.id ℝ _, id, isOpen_univ,
      contDiffOn_id, fun _ _ ↦ mem_univ _, fun _ _ ↦ mem_univ _, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | sectionCell _ _ hh _ i ih =>
    obtain ⟨k, U, P, g, ho, hc, hp, hs, hl, hr⟩ := ih
    exact section_chart ho hc hp hs hl hr hh i
  | stripCell _ _ hh _ i ih =>
    obtain ⟨k, U, P, g, ho, hc, hp, hs, hl, hr⟩ := ih
    exact strip_chart ho hc hp hs hl hr hh i

#print axioms section_chart
#print axioms strip_chart
#print axioms cell_chart

end DefinableGradient.Observations.Pieces
