module

public import DefinableGradient.ExteriorVisitData

/-! # Excursions at an accessed width -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits

open WidthVisits

set_option maxHeartbeats 1000000 in
-- The restricted chart and disk have the original data through several inherited fields.
/-- Lemma 4.2 (lem:exterior-visits), both conclusions.
The radius K can be chosen arbitrarily large for recurrence.
K = 2 suffices for the return estimate. -/
theorem visits_original : VisitsStatement := by
  intro C a ha u hu
  obtain ⟨hm,_,_⟩ := access C ha
  obtain ⟨W,hW,ho,hc,hcol⟩ := smooth C ha hm
  let D := width C ha hm hW ho hc hcol
  have hF := family_eq C ha hm hW ho hc hcol
  obtain ⟨hfamily,_⟩ := family_data C ha hm hW ho hc hcol
  let G := fun K : ℝ ↦ {t ∈ C.𝓙 | ‖u t‖ ≤ K - 1}
  have hprev : previous D :=
    ⟨C.atLeastTwo,C.j,C.leDim,C.prev,C.rank⟩
  have he : EqOn u (profile D) D.𝓙 := fun _ ht ↦ hu _ ht.1
  have data (K : ℝ) (hK : 2 ≤ K) :=
    disk_data (disk D K hK) hprev hK he (G := G K) (fun _ h ↦ h.2)
  have hbad (K : ℝ) (hK : 2 ≤ K) : G K ∉ C.𝓓 := by
    obtain ⟨B₁,h₁,hs,w,hw,hcost⟩ := (data K hK).1
    exact not_late C ha hu (K := K) (fun _ h ↦ h.2) h₁
      (hs.trans inter_subset_left) hw hcost
  constructor
  · intro c hc' h
    apply hbad (c+2) (by linarith)
    refine C.time.upward (C.time.inter C.visits.1 h) ?_
      (fun _ ht ↦ C.time.domain C.visits.1 ht.1)
    intro t ht
    have hle : ‖u t‖ ≤ c := le_of_not_gt (fun hgt ↦ ht.2.2 ⟨ht.1,hgt⟩)
    exact ⟨ht.1,by linarith⟩
  · intro O hO f hf
    have hm' : O ∩ W ∈ D.family := by
      rw [show D.family = _ from hF]
      refine ⟨⟨inter_subset_left.trans hO.1,?_,?_⟩,inter_subset_right⟩
      · exact (C.S.defSet_pos hm _).mpr (C.S.boolean hm
          ((C.S.defSet_pos hm _).mp hO.2.1) ((C.S.defSet_pos hm _).mp hW.2.1)).1
      · exact C.time.upward (C.time.inter hO.2.2 hW.2.2)
          (fun _ ht ↦ ⟨ht.1.1,ht.1.2,ht.2.2⟩) (fun _ ht ↦ C.time.domain C.visits.1 ht.1)
    have hd : C.S.DefSet (O ∩ W) := (hfamily.members _
      (show O ∩ W ∈ {E ∈ C.baseFamily | E ⊆ W} from hF ▸ hm')).2
    obtain ⟨B,hB,hs,hret⟩ := (data 2 le_rfl).2 _ hm' f
      (C.S.defMap_subset hm one_pos hf hd inter_subset_left)
    exact ⟨B,hB,fun _ ht ↦ ⟨(hs ht).1.1,(hs ht).2.1⟩,hret⟩

#print axioms visits_original

end DefinableGradient.Excursions
