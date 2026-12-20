module

public import DefinableGradient.WorkOrderContinuity

/-! # Definability on the complete energy cylinder -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable {m : ℕ} {V : Set (Point m)} {α β : Point m → ℝ}
    {e : Point m × ℝ → ℝ} {y : Point m} {v E : ℝ}

open Choice EnergyBands

/-- Theorem 3.32 (nri:tilted:order, eq:work-inverse).
The three branches give a graph test in the original coordinates. -/
theorem label_def {S : OMinimal} (hm : 0 < m)
    (ha : S.DefScalar V α) (hc : S.DefScalar V β)
    (he : Cap.DefGraph S (V ×ˢ Ioo 0 1) (singletonCoord ∘ e))
    (hb : ∀ y ∈ V, StrictMonoOn (fun t ↦ e (y, t)) (Ioo 0 1) ∧
      BijOn (fun t ↦ e (y, t)) (Ioo 0 1) (Ioo (α y) (β y))) :
    Cap.DefGraph S (V ×ˢ univ) (singletonCoord ∘ label α β e) := by
  let d := m+1
  let y := fun z : Point (d+1) ↦ fstCoord m 1 (fstCoord d 1 z)
  let E := fun z : Point (d+1) ↦ last m 1 (fstCoord d 1 z) 0
  let v := fun z : Point (d+1) ↦ last d 1 z 0
  let D := V ×ˢ Ioo (0 : ℝ) 1
  have hy : Tuple y := fun j ↦ first d 1 (j.castAdd 1)
  have hE : Term E := first d 1 ((0 : Fin 1).natAdd m)
  have ht : Term v := second d 1 0
  have h₁ : Test S (fun z ↦ ∃ a : ℝ, (y z ∈ V ∧ a = α (y z)) ∧ E z ≤ a ∧ v z = 0) := by
    apply exists_real (Nat.succ_pos _)
    have hu := second (d+1) 1 0
    exact (scalar ha (Nat.succ_pos _) hm (hy.lift 1) hu).conj
      (((hE.lift 1).le hu S).conj ((ht.lift 1).eq (Formula.const 0) S))
  have h₂ : Test S (fun z ↦ (y z,v z) ∈ D ∧ E z = e (y z,v z)) := by
    have he' : S.DefScalar (Cap.pair '' D) (e ∘ readPair) := graph_iff.mp he
    apply iff_test (scalar he' (Nat.succ_pos _) (Nat.succ_pos _) (hy.cat ht.single) hE)
    intro z
    change (Cap.pair (y z,v z) ∈ Cap.pair '' D ∧
      E z = e (readPair (Cap.pair (y z,v z)))) ↔ _
    rw [read_pair]
    exact and_congr_left fun _ ↦
      ⟨fun ⟨w,hw,hw'⟩ ↦ (Function.LeftInverse.injective read_pair hw') ▸ hw,
        fun h ↦ mem_image_of_mem _ h⟩
  have h₃ : Test S (fun z ↦ ∃ a : ℝ, (y z ∈ V ∧ a = β (y z)) ∧ a ≤ E z ∧ v z = 1) := by
    apply exists_real (Nat.succ_pos _)
    have hu := second (d+1) 1 0
    exact (scalar hc (Nat.succ_pos _) hm (hy.lift 1) hu).conj
      ((hu.le (hE.lift 1) S).conj ((ht.lift 1).eq (Formula.const 1) S))
  apply graph_iff.mpr
  change S.DefScalar (Cap.pair '' (V ×ˢ univ)) (label α β e ∘ readPair)
  apply scalar_of_test
  apply iff_test (h₁.disj (h₂.disj h₃))
  intro z
  have hx : fstCoord d 1 z ∈ Cap.pair '' (V ×ˢ univ) ↔ y z ∈ V := by
    constructor
    · rintro ⟨w,hw,hw'⟩
      change (readPair (fstCoord d 1 z)).1 ∈ V
      rw [← hw',read_pair]
      exact hw.1
    · exact fun h ↦ ⟨_,⟨h,mem_univ _⟩,pair_read _⟩
  rw [hx]
  change _ ↔ y z ∈ V ∧ v z = label α β e (y z,E z)
  constructor
  · rintro (⟨_,⟨h,rfl⟩,hle,hv⟩|⟨h,he'⟩|⟨_,⟨h,rfl⟩,hle,hv⟩)
    · exact ⟨h,hv.trans (ite_eq_left hle).symm⟩
    · rw [he',label_inverse (hb _ h.1).2 h.2]
      exact ⟨h.1,rfl⟩
    · have hmid := (hb _ h).2.mapsTo (show (1/2 : ℝ) ∈ Ioo 0 1 by norm_num)
      have hl := (hmid.1.trans hmid.2).trans_le hle
      exact ⟨h,by simp only [label,ite_eq_right hl.not_ge,ite_eq_right hle.not_gt,hv]⟩
  · rintro ⟨h,hv⟩
    by_cases hh : E z ≤ α (y z)
    · exact Or.inl ⟨_,⟨h,rfl⟩,hh,hv.trans (ite_eq_left hh)⟩
    by_cases hl : E z < β (y z)
    · have ht' := (label_active (hb _ h).2 (E z)).2
      have hi := show E z ∈ Ioo (α (y z)) (β (y z)) from ⟨lt_of_not_ge hh,hl⟩
      exact Or.inr (Or.inl ⟨⟨h,hv ▸ ht'.1.mpr hi⟩,by rw [hv,ht'.2 hi]⟩)
    · exact Or.inr (Or.inr ⟨_,⟨h,rfl⟩,le_of_not_gt hl,by
        simpa only [label,ite_eq_right hh,ite_eq_right hl] using hv⟩)

#print axioms label_def

end DefinableGradient.Levels.WorkOrder
