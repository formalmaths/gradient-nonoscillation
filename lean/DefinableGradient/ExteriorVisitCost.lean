module

public import DefinableGradient.ExteriorVisitSmooth

/-! # Bounded work on the late visits of a disk -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.WidthVisits
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits

/-- Lemma 4.2 (lem:exterior-visits). Disk visits of Setting 3.38,
with coordinates given by the actual inverse of Λ. -/
def diskVisits (A : Anchored) : DiskVisits :=
  let T := A.J ∩ A.x ⁻¹' (A.Λ '' (A.W ×ˢ A.D))
  let S := Metric.closedBall (0 : Point A.k) A.K
  let z := fun t ↦ (A.invΛ (A.x t)).2
  { toAnchored := A
    Sdisk := S
    closedDisk := rfl
    times := T
    domain := rfl
    y := fun t ↦ (A.invΛ (A.x t)).1
    z := z
    coordinates := by
      intro t ht
      refine ⟨?_,rfl⟩
      obtain ⟨p,hp,h⟩ := ht.2
      change A.invΛ (A.x t) ∈ A.W ×ˢ A.D
      rw [← h,A.inverse.2.1 hp]
      exact hp
    Ldisk := T ∩ z ⁻¹' S
    inDisk := rfl }

#print axioms diskVisits

/-- Lemma 4.2 (lem:exterior-visits, eq:exterior-diameter).
Use the zero observation in 3.41 and the half-tolerance inclusion
from 3.39. Restrict first at a fixed tolerance to bound the label. -/
theorem disk_cost (D : DiskVisits) (hp : previous D.toWidth) {G : Set ℝ}
    {u : ℝ → Point D.k} (hu : EqOn u (profile D.toWidth) D.𝓙)
    (hg : ∀ t ∈ G, ‖u t‖ ≤ D.K - 1) :
    ∃ B₁ ∈ D.𝓓, B₁ ⊆ D.𝓙 ∧ ∃ w : ℝ → ℝ, Bornology.IsBounded (w '' (G ∩ B₁)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ B₂ ∈ D.𝓓, B₂ ⊆ B₁ ∧
        ∀ s ∈ G ∩ B₂, ∀ t ∈ G ∩ B₂, s ≤ t → Icc s t ⊆ G ∩ B₂ →
          w t - w s ≤ ε - (16 : ℝ)⁻¹ * Metric.diam (u '' Icc s t) := by
  have hW := D.baseW.1
  have hb : Bornology.IsBounded ((fun _ : Point D.m ↦ (0 : Point 1)) '' D.W) :=
    (isCompact_singleton (x := (0 : Point 1))).isBounded.subset (fun _ ⟨_,_,he⟩ ↦ he.symm)
  obtain ⟨E,hE,_,_,_,w,_,_,_,_,hw,_,_,_,_,hc⟩ :=
    work_original D hp 1 _ hW D.baseW.2 (fun _ ↦ 0) contDiffOn_const hb
      (D.S.defConst (n := ⟨D.m,D.positiveDim⟩) (m := 1) hW.2.1 0)
  obtain ⟨B,hB,hs,hi,_⟩ := disk_inclusion D E hE (1/2) (by constructor <;> norm_num)
  obtain ⟨A,hA,ha,_⟩ := hc 1 zero_lt_one
  have hL : G ∩ B ⊆ D.Ldisk := by
    intro t ht
    refine hi ⟨ht.2,?_⟩
    rw [← hu (hs ht.2)]
    linarith only [hg _ ht.1]
  let w' := fun t ↦ w (D.y t,D.energyAt t)
  refine ⟨B ∩ A,D.time.inter hB hA,inter_subset_left.trans hs,w',hw.subset ?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨(D.y t,D.energyAt t),⟨(ha ⟨ht.2.2,hL ⟨ht.1,ht.2.1⟩⟩).2,mem_univ (D.energyAt t)⟩,rfl⟩
  intro ε hε
  obtain ⟨V,hV,_,h⟩ := hc ε hε
  have hsub : G ∩ ((B ∩ A) ∩ V) ⊆ V ∩ D.Ldisk :=
    fun _ ht ↦ ⟨ht.2.2,hL ⟨ht.1,ht.2.1.1⟩⟩
  refine ⟨_,D.time.inter (D.time.inter hB hA) hV,inter_subset_left,?_⟩
  intro s hs' t ht hst hI
  refine (h s (hsub hs') t (hsub ht) hst (hI.trans hsub)).trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)) _)
  have he : EqOn u (profile D.toWidth) (Icc s t) :=
    fun x hx ↦ hu (hs (hI hx).2.1.1)
  rw [he.image_eq]
  exact le_max_left _ _

#print axioms disk_cost

end DefinableGradient.Excursions.WidthVisits
