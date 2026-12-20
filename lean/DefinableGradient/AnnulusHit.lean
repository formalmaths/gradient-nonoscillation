module

public import DefinableGradient.AnnulusBad

/-! # Ordered visits force a hit on the chosen graph -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Annulus
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) {q : ℕ+} {j : Point (C.m + 1) → Point q}
    {D G : Set ℝ} {O E Z : Set (Point (C.m + 1))}
    {A W : Set (Point C.m)} {a : Point C.m → ℝ}

/-- Lemma 4.9 (lem:annulus-transfer, eq:annulus-hit). The ordered
large and small visits have a common connecting interval over W.
Use the intermediate value theorem with the moving target θa. -/
theorem hit (ha : a ∈ C.accessed) (hG : G ∈ C.𝓓)
    (hr : Recurrent C.J C.𝓓 (C.J \ C.cut a (1 / 16)))
    (hW : W ∈ C.baseFamily) (hc : ContinuousOn a W)
    {θ : Point C.m → ℝ} (hθ : ContinuousOn θ W)
    (hi : ∀ b ∈ W, θ b ∈ Icc (3 / 5 : ℝ) (9 / 10)) :
    ∃ t ∈ G ∩ (C.𝓙 ∩ C.B ⁻¹' W), C.ρ t = θ (C.B t) * a (C.B t) := by
  let u := fun t ↦ (a (C.B t))⁻¹ • C.n t
  have hu : ∀ t ∈ C.𝓙, u t = (a (C.B t))⁻¹ • C.n t := fun _ _ ↦ rfl
  have hl := (visits_original C a ha u hu).1 1 one_pos
  let R := fun i : Fin 2 ↦ if i = 0 then {t ∈ C.𝓙 | 1 < ‖u t‖} else C.J \ C.cut a (1 / 16)
  have hmax : MaximalTimeFilter (d := dim C.m C.k) C.J C.𝓓 C.x C.A :=
    ⟨C.time,C.alternation,C.maximal⟩
  have hs (i) : R i ⊆ C.J := by
    unfold R
    split
    · exact fun _ ht ↦ C.time.domain C.visits.1 ht.1
    exact sdiff_subset
  have hrec (i) : Recurrent C.J C.𝓓 (R i) := by
    unfold R
    split
    · exact hl
    exact hr
  obtain ⟨I,⟨x,_,y,_,_,rfl⟩,hsub,t,ht,hm⟩ :=
    ordered_visits hmax (C.time.inter hG hW.2.2) (by decide : 0 < 2) R hs hrec
  have ht₀ : t 0 ∈ {t ∈ C.𝓙 | 1 < ‖u t‖} := (ht 0).2
  have ht₁ : t 1 ∈ C.J \ C.cut a (1 / 16) := (ht 1).2
  have hv := (Icc_subset_Icc (ht 0).1.1 (ht 1).1.2).trans hsub
  have hj : Icc (t 0) (t 1) ⊆ C.𝓙 := fun _ h ↦ (hv h).2.1
  have hb : ContinuousOn C.B (Icc (t 0) (t 1)) :=
    (Barrier.NoReturn.visits_data C.toNormal).2.continuousOn.fst.mono hj
  have hcont : ContinuousOn (fun v ↦ θ (C.B v) * a (C.B v) - C.ρ v) (Icc (t 0) (t 1)) :=
    ((hθ.mul hc).comp hb (fun _ h ↦ (hv h).2.2)).sub (C.radii.2.1.mono hj)
  have hb' (i) : C.B (t i) ∈ W := (hsub (ht i).1).2.2
  have hp (i) := (ha.1.1 _ (hW.1 (hb' i))).le
  have hleft : θ (C.B (t 0)) * a (C.B (t 0)) - C.ρ (t 0) ≤ 0 := by
    rw [WidthVisits.radius C ha hu ht₀.1,mul_comm (θ _)]
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left
      (((hi _ (hb' 0)).2.trans (by norm_num : (9 / 10 : ℝ) ≤ 1)).trans ht₀.2.le) (hp 0))
  have hright : 0 ≤ θ (C.B (t 1)) * a (C.B (t 1)) - C.ρ (t 1) := by
    apply sub_nonneg.mpr
    refine le_of_not_ge fun he ↦ ht₁.2 ⟨(hsub (ht 1).1).2.1,?_⟩
    exact (mul_le_mul_of_nonneg_right (le_trans (by norm_num) (hi _ (hb' 1)).1) (hp 1)).trans he
  obtain ⟨v,hmv,he⟩ := intermediate_value_Icc (hm (by decide : (0 : Fin 2) < 1)).le
    hcont (show (0 : ℝ) ∈ Icc _ _ from ⟨hleft,hright⟩)
  exact ⟨v,hv hmv,(sub_eq_zero.mp he).symm⟩

#print axioms hit

end DefinableGradient.Lift.Annulus
