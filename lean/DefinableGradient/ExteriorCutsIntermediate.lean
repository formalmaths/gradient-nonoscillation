module

public import DefinableGradient.ExteriorVisitOriginal
public import DefinableGradient.NoReturnOriginal

/-! # Intermediate widths on an ordered excursion -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.Exterior
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits

variable (C : Data) {a b : Point C.m → ℝ} {l p c : ℝ} {D G : Set ℝ}

/-- Lemma 4.3 (lem:exterior). Choose the smooth base before testing
a radial cut. In dimension zero the width is constant. -/
theorem smooth (ha : a ∈ C.widths) :
    ∃ O ∈ C.baseFamily, IsOpen O ∧ ContDiffOn ℝ 3 a O := by
  rcases Nat.eq_zero_or_pos C.m with h|h
  · have he (x : Point C.m) : x = 0 := by
      ext i
      have := i.isLt
      omega
    refine ⟨C.U,⟨Subset.rfl,C.base.2,?_⟩,C.base.1,
      (contDiffOn_const (c := a 0)).congr (fun x _ ↦ congrArg a (he x))⟩
    exact C.time.upward C.visits.1 (fun _ ht ↦ ⟨ht,(C.tube.1 (C.coords _ ht).1).1⟩)
      (fun _ ht ↦ C.time.domain C.visits.1 ht.1)
  obtain ⟨O,hs,ho,hd,hO,hc⟩ := C.toNormal.width_cell h ha.2
  exact ⟨O,⟨hs,hd,hO⟩,ho,hc⟩

/-- Lemma 4.3 (lem:exterior, eq:exterior-intermediate).
Two ordered visits on the same late interval force a visit to the
closed intermediate region by continuity of the two radial tests. -/
theorem intermediate (ha : a ∈ C.widths) (hl : 0 < l) (hp : 0 < p) (hlp : l < p)
    (h₁ : C.J \ C.cut a l ∉ C.𝓓) (h₂ : C.cut a p ∉ C.𝓓) :
    Recurrent C.J C.𝓓 {t ∈ C.𝓙 | l * a (C.B t) ≤ C.ρ t ∧ C.ρ t ≤ p * a (C.B t)} ∧
    a ∈ C.accessed := by
  obtain ⟨O,hO,_,hc⟩ := smooth C ha
  suffices hh : Recurrent C.J C.𝓓 {t ∈ C.𝓙 |
      l * a (C.B t) ≤ C.ρ t ∧ C.ρ t ≤ p * a (C.B t)} from
    ⟨hh,ha,l,p,hl,hp,hlp,hh⟩
  intro hbad
  have hmax : MaximalTimeFilter (d := dim C.m C.k) C.J C.𝓓 C.x C.A :=
    ⟨C.time,C.alternation,C.maximal⟩
  have hJ (r : ℝ) : C.cut a r ⊆ C.J := fun _ ht ↦ C.time.domain C.visits.1 ht.1
  let E := fun i : Fin 2 ↦ if i = 0 then C.cut a l else C.J \ C.cut a p
  have hs (i) : E i ⊆ C.J := by
    unfold E
    split
    · exact hJ _
    · exact sdiff_subset
  have hr (i) : Recurrent C.J C.𝓓 (E i) := by
    unfold Recurrent E
    split
    · exact h₁
    · rwa [sdiff_sdiff_cancel_left (hJ p)]
  obtain ⟨I,⟨x,_,y,_,_,rfl⟩,hi,t,ht,hm⟩ :=
    ordered_visits hmax (C.time.inter hO.2.2 hbad) (by decide : 0 < 2) E hs hr
  have ht₀ : t 0 ∈ C.cut a l := (ht 0).2
  have ht₁ : t 1 ∈ C.J \ C.cut a p := (ht 1).2
  have hsub := (Icc_subset_Icc (ht 0).1.1 (ht 1).1.2).trans hi
  have hv : Icc (t 0) (t 1) ⊆ C.𝓙 := fun _ h ↦ (hsub h).1.1
  have hb : ContinuousOn C.B (Icc (t 0) (t 1)) :=
    (Barrier.NoReturn.visits_data C.toNormal).2.continuousOn.fst.mono hv
  have hcont : ContinuousOn (fun v ↦ p * a (C.B v) - C.ρ v) (Icc (t 0) (t 1)) :=
    (continuousOn_const.mul (hc.continuousOn.comp hb (fun _ h ↦ (hsub h).1.2))).sub
      (C.radii.2.1.mono hv)
  have hleft : p * a (C.B (t 0)) - C.ρ (t 0) ≤ 0 := by
    apply sub_nonpos.mpr
    exact le_of_not_ge (fun he ↦ (hi (ht 0).1).2.2 ⟨ht₀.1,ht₀.2,he⟩)
  have hright : 0 ≤ p * a (C.B (t 1)) - C.ρ (t 1) :=
    sub_nonneg.mpr (le_of_not_ge (fun he ↦ ht₁.2 ⟨(hi (ht 1).1).1.1,he⟩))
  obtain ⟨v,hv',he⟩ := intermediate_value_Icc (hm (by decide : (0 : Fin 2) < 1)).le
    hcont (show (0 : ℝ) ∈ Icc _ _ from ⟨hleft,hright⟩)
  have he' : p * a (C.B v) = C.ρ v := sub_eq_zero.mp he
  have hpos := ha.1 _ (hO.1 (hsub hv').1.2)
  exact (hsub hv').2.2 ⟨hv hv',(mul_le_mul_of_nonneg_right hlp.le hpos.le).trans_eq he',he'.ge⟩

#print axioms smooth
#print axioms intermediate

end DefinableGradient.Excursions.Exterior
