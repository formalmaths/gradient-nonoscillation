module

public import DefinableGradient.VisitWorkDiameter
public import DefinableGradient.WorkOrderOriginal

/-! # Completed work on the physical profile disk -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits
open Matrix OMinimal Formula Minimum NormalChart Time

open DiskWork

set_option maxHeartbeats 1000000 in
-- The disk comparison and the level-choice profile have dependent dimensions.
/-- Lemma 3.41 (lem:s3-work). Apply the completed work theorem to
the physical disk, then use the toll estimate for its final observation. -/
theorem work_original : WorkStatement := by
  intro C hp p O hO ho φ hc hb hd
  let A := comparison C hO ho hc hb hd
  obtain ⟨_,hU,hφ⟩ := comparison_base C hO ho hc hb hd
  obtain ⟨E,hE,he,n,q,r,s,R,hR,j,l,w,e,v,f,d,hj,hjb,hjd,hl,hlb,hld,hw,hwb,
    hsmall,_,_,_,_,_,_,_,_,_,hmono,hlim,_,hcost,hup⟩ :=
    Levels.work_order_original A (1 + A.k.val * Metric.diam A.K) rfl
  have hEU : E ⊆ A.U := (A.family.members _ hE).1
  have hr := lt_of_lt_of_le zero_lt_one hR
  have hEW := (hEU.trans hU).trans inter_subset_left
  refine ⟨E,hE.1,he,n,j,w,hj,hjb,hjd,hw,hwb,?_,?_,?_,?_,?_⟩
  · exact fun y hy ↦ ⟨(hU (hEU hy)).2,hEW hy⟩
  · intro τ hτ
    obtain ⟨V,hV,hs,h⟩ := hsmall τ hτ
    exact ⟨V,hV.1,hs,fun y hy c ↦ (hφ _ (hEU (hs hy)) c).trans (h _ hy c)⟩
  · intro y hy a b hab
    rcases hab.eq_or_lt with rfl|h
    · exact le_rfl
    · exact (hmono y hy a b h).1
  · intro F hF
    obtain ⟨a,ha⟩ := hlim E hE F hF (Subset.refl _)
    refine ⟨a,?_⟩
    intro ε hε
    obtain ⟨V,hV,h⟩ := ha ε hε
    exact ⟨V,hV.1,h⟩
  · apply DiskWork.diameter C hp hr hE.1 he hEW hl hlb hld
    apply transfer_inequalities C hEU he hl hcost
    intro ε hε
    obtain ⟨V,hV,hs,h⟩ := hup ε hε
    exact ⟨V,hV.1,hs,h⟩

#print axioms work_original

end DefinableGradient.Visits
