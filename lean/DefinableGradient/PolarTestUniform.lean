module

public import DefinableGradient.PolarTestCylinder

/-! # Uniform membership on polar boxes -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.PolarTests
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits FrameWeighted

variable (C : Data) {W O : Set (Point C.m)} {a : Point C.m → ℝ}
    {R p τ : ℝ} {t : ℝ} {b : Point C.m}

open ScalarCounts Levels.BandCells
variable {E : Set (Point (C.m + 1))}

/-- Lemma 4.4 (lem:polar-type, eq:polar-test). On the finite
intersection of graph-free sets, the list below any allowed radius
is independent of the time, the base point, and the radius. -/
theorem uniform_test (hR : 1 < R) (he : C.S.DefSet E) :
    ∃ D ∈ C.exterior, ∃ flag : Bool, D ⊆ C.positiveTimes ∧
        (dimension E < ((C.m + 1 : ℕ) : EReal) → flag = false) ∧
        ∀ t ∈ D, ∀ (b : Point C.m) (s : ℝ), 0 < s → ‖b - C.B t‖ ≤ R * C.ρ t →
          C.ρ t / R ≤ s → s ≤ R * C.ρ t →
            b ∈ C.U ∧ (concatenate b (singletonCoord s) ∈ E ↔ flag = true) := by
  classical
  obtain ⟨W,hw,ho,l,f,ξ,hf,hd,hξ⟩ := cylinders C he
  choose G hG _ _ ha using fun i ↦ graph_free C hw ho (hf i).1 (hf i).2.1 (hf i).2.2 hR
  obtain ⟨D,hD,hB,hsub⟩ := (exterior_original C).1.1.restrictFinite
    (base_ball C hw (zero_lt_one.trans hR)) G hG Finset.univ
  let low := fun i ↦ ∀ t ∈ G i, ∀ b ∈ ball C t R, f i b < C.ρ t / R
  let L := Finset.univ.filter low
  let k : Fin (l + 1) := ⟨L.card,Nat.lt_succ_of_le (by simpa using Finset.card_le_univ L)⟩
  refine ⟨D,hD,ξ k,fun _ ht ↦ (hB ht).1,fun h ↦ hd h k,?_⟩
  intro t ht b s hs hb hl hu
  have hb' : b ∈ ball C t R := Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])
  have hx := (hB ht).2 hb'
  have cmp (i : Fin l) : (low i ∧ f i b < s) ∨ (¬low i ∧ s < f i b) := by
    have hi := hsub i (Finset.mem_univ i) ht
    by_cases h : low i
    · exact .inl ⟨h,(h t hi b hb').trans_le hl⟩
    exact .inr ⟨h,hu.trans_lt (((ha i).resolve_left h) t hi b hb')⟩
  have hlow : lower f b s = L := by
    ext i
    simp only [lower,L,Finset.mem_filter,Finset.mem_univ,true_and]
    rcases cmp i with ⟨h,h'⟩|⟨h,h'⟩
    · exact iff_of_true h' h
    exact iff_of_false h'.not_gt h
  refine ⟨hw.1 hx,hξ b hx s hs ?_ k (congrArg Finset.card hlow)⟩
  intro i
  exact (cmp i).elim (fun h ↦ h.2.ne') (fun h ↦ h.2.ne)

#print axioms uniform_test

end DefinableGradient.Excursions.PolarTests
