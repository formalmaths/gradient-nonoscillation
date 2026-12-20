module

public import DefinableGradient.BandCellsSmoothCover

/-! # Simultaneous finite smooth refinement for the section and trace maps -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart Cover

open Blocks
variable {S : OMinimal} {d n : ℕ} {U : Set (Point d)} {ι : Type} [Finite ι]

/-- Lemma 3.24 (lem:band-cells). The regularity cover can be applied
to a definable map on its actual domain by extending it by zero. -/
theorem total_map (hu : S.DefSet U) {f : Point d → Point n} (hf : S.DefMap U f) :
    ∃ g, S.DefMap univ g ∧ EqOn g f U := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · exact ⟨f,RankAux.point_def S _ _,fun _ _ ↦ rfl⟩
  let g := fun x ↦ if x ∈ U then f x else 0
  refine ⟨g,?_,fun _ hx ↦ ite_eq_left hx⟩
  have hm := Nat.add_pos_left hd n
  have hz : Tuple (fun _ : Point (d + n) ↦ (0 : Point n)) := fun _ ↦ Formula.const 0
  apply map_of_test
  apply iff_test ((graph hf hm hd (first _ _) (second _ _)).disj
    (((first d n).mem hm hd hu).neg.conj ((second d n).eq hz S)))
  intro z
  by_cases h : fstCoord d n z ∈ U <;> simp [g,h]

/-- Lemma 3.24 (lem:band-cells). A definable partition on which all
specified maps are C². Used for both the heights and the traces. -/
theorem smooth_partition (hn : 0 < n) (hu : S.DefSet U)
    {f : ι → Point d → Point n} (hf : ∀ i, S.DefMap U (f i)) :
    ∃ F : Set (Set (Point d)), F.Finite ∧ IsPartition U F ∧
      ∀ V ∈ F, S.DefSet V ∧ ∀ i, ContDiffOn ℝ 2 (f i) V := by
  classical
  choose g hg he using fun i ↦ total_map hu (hf i)
  choose G hG hc hd using fun i ↦ smooth_cover hn S d (g i) (hg i)
  have inst (i : ι) : Finite (G i) := (hG i).to_subtype
  obtain ⟨F,hF,hp,h⟩ := incidence_parts hu
    (fun a : Σ i, G i ↦ a.2.val) (fun a ↦ (hd _ _ a.2.property).1)
  refine ⟨F,hF,hp,fun V hv ↦ ⟨(h V hv).1,?_⟩⟩
  intro i
  obtain ⟨x,hx⟩ := (hp.1 _ hv).2
  obtain ⟨B,hB,hxb⟩ := hc i x
  have hs : V ⊆ B := ((h V hv).2 ⟨i,B,hB⟩).resolve_right
    (fun hd ↦ disjoint_left.mp hd hx hxb)
  exact ((hd i B hB).2.mono hs).congr (fun y hy ↦ (he i ((hp.1 _ hv).1 hy)).symm)

#print axioms total_map
#print axioms smooth_partition

end DefinableGradient.Levels.BandCells
