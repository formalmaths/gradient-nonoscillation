module

public import DefinableGradient.BarrierLevelRadius
public import DefinableGradient.BarrierLevelPoint
public import DefinableGradient.QuadraticFields

/-! # Generic continuous cutoff for the family of negative levels -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Barrier
open Generic

/-- Lemma 2.58 (nri:s2:barrier), apply Lemma 2.56 to each normal slice,
then choose its cutoff definably and restrict it to a continuity locus. -/
theorem level_cutoff (hang : AngularStatement) {S : OMinimal} {m : ℕ} {k : ℕ+}
    {U A : Set (Point m)} {D : Set (Point (m + k.val))} {G : Point (m + k.val) → ℝ}
    (h : Data S m k U D G) (ho : IsOpen A) (hd : S.DefSet A) {R L : Point m → ℝ}
    (hR : Positive S A R) (hL : Positive S A L)
    (hball : ∀ b ∈ A, ∀ y : Point k, ‖y‖ < R b → concatenate b y ∈ D)
    (hslice : ∀ b ∈ A, ContDiffOn ℝ 1 (fun y : Point k ↦ G (concatenate b y))
      (Metric.ball 0 (R b)) ∧ S.DefScalar (Metric.ball 0 (R b)) (fun y ↦ G (concatenate b y))) :
    ∃ E, Good S A E ∧ ∃ κ, S.DefScalar E κ ∧ ContinuousOn κ E ∧
      ∀ b ∈ E, κ b ∈ Ioc (0 : ℝ) 1 ∧ ∀ a ∈ Ioo 0 (κ b),
        ∃ r, LevelRadius A D G (vertGrad G) R L b a r := by
  apply select_level_cutoff ho hd
    (@level_radius_test S m k A D G (vertGrad G) R L hR.1 hL.1 h.potential.2 h.fields.2.2.2)
  intro b hb
  obtain ⟨κ,hκ,hw⟩ := level_point_of_angular hang (hR.2.2 b hb) (hL.2.2 b hb)
    (hslice b hb).1 (hslice b hb).2
  refine ⟨κ,hκ,?_⟩
  intro a ha
  obtain ⟨η,hη,hbound⟩ := hw a ha
  refine ⟨η,(level_radius_iff hb (hball b hb) ha.1).mpr ⟨hη,?_⟩⟩
  intro y hy hyr he
  simpa only [vertGrad_cat] using hbound y hy hyr he

#print axioms level_cutoff
end DefinableGradient.Barrier
