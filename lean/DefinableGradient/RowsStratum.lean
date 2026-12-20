module

public import DefinableGradient.RowsRank

/-! # A single rank off the exceptional locus -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Rows
open OMinimal Formula Minimum

open Matrix WithLp FrameCalc
variable {S : OMinimal} {m n q : ℕ+} {U : Set (Point m)} {Z : Set (Point n)}
  {D : Set (Point m × Point n)} {f : Point m × Point n → Point q}
  {θ : Point m × Point n → ℝ} {𝓣 : Set (Set (Point m))}

/-- Lemma 3.10 (lem:rows), select a single rank r between zero and m
on a member of the family disjoint from E. -/
theorem rank_stratum (hT : CompleteOpenFamily (m := m) S U 𝓣)
    (hb : Bornology.IsBounded Z) (ho : IsOpen D) (hd : U ×ˢ Z ⊆ D)
    (hc : ContDiffOn ℝ 1 f D) (hf : DefPairMap S D f)
    (hfb : Bornology.IsBounded (f '' (U ×ˢ Z)))
    (ht : DefPairMap S (U ×ˢ Z) (singletonCoord ∘ θ))
    (hθ : ∀ y ∈ U, ∀ z ∈ Z, 1 ≤ θ (y, z) ∧ ‖vertical f y z‖ ≤ θ (y, z)) :
    ∃ V ∈ 𝓣, ∃ r : ℕ, r ≤ m.val ∧ Disjoint V (exceptional f θ U Z) ∧
      ∀ y ∈ V, Bornology.IsBounded (vectors f θ Z y) ∧
        Module.finrank ℝ (Submodule.span ℝ (vectors f θ Z y)) = r := by
  obtain ⟨_,_,he,hbound⟩ := bounded_base hT hb ho hd hc hf hfb ht hθ
  have hv := vector_map m.pos q.pos ho hd hc hf ht (fun y hy z hz ↦ (hθ y hy z hz).1)
  let L := vectors f θ Z
  let E := exceptional f θ U Z
  let rank (y) := Module.finrank ℝ (Submodule.span ℝ (L y))
  let A (i : Fin (m.val+1)) := {y ∈ U \ E | rank y = i.val}
  have ha (i) : A i ⊆ U := fun _ h ↦ h.1.1
  have hdef (i) : S.DefSet (A i) := by
    have h := rank_test hv m.pos n.pos hT.base
    have h₀ : Test S (fun y ↦ y ∈ U \ E) := (hT.members _ he).2
    apply iff_test (h₀.conj ((h i.val).conj (h (i.val+1)).neg))
    intro y
    apply and_congr_right
    intro hy
    change ((y ∈ U ∧ i.val ≤ rank y) ∧ ¬ (y ∈ U ∧ i.val+1 ≤ rank y)) ↔ rank y = i.val
    simp only [hy.1,true_and]
    omega
  have hall (y) (hy : y ∈ U \ E) : ∃ i, y ∈ A i := by
    have hl : rank y ≤ m.val := (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
    exact ⟨⟨rank y,Nat.lt_succ_of_le hl⟩,hy,rfl⟩
  obtain ⟨i,hi⟩ := finite_case hT he ha hdef hall
  refine ⟨_,hi,i.val,Nat.le_of_lt_succ i.isLt,disjoint_left.mpr (fun _ h ↦ h.1.2),?_⟩
  exact fun y hy ↦
    ⟨(InnerProductSpace.toDual ℝ (Point m)).symm.isometry.lipschitzWith.isBounded_image
    (hbound y hy.1),hy.2⟩

#print axioms rank_stratum

end DefinableGradient.NormalChart.Rows
