module

public import DefinableGradient.CoverRotateBand
public import DefinableGradient.CoverBandLift
public import DefinableGradient.CoverOpenBands

/-! # Induction on dimension for open sets with a transverse boundary direction -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Cover

/-- Lemma 2.37 (pre:cover). Rotate the transverse direction to the
last axis, subdivide the resulting bands above a dense family of
base pieces with controlled endpoints, and undo the rotation. -/
theorem directed_whitney {m : ℕ} {S : OMinimal} {U : Set (Point (m + 1))}
    {v : Point (m + 1)} (hm : 0 < m) (hd : S.DefSet U) (ho : IsOpen U)
    (hv : Directed S U v) (ih : ∀ D : Set (Point m), S.DefSet D → IsOpen D →
      DensePieces (fun W ↦ S.DefSet W ∧ Whitney W) D) :
    DensePieces (fun W ↦ S.DefSet W ∧ Whitney W) U := by
  obtain ⟨R, P, hp, hsub, ht⟩ := rotate_directed hv
  have hgoal : DensePieces (fun W ↦ S.DefSet W ∧ Whitney W) (R '' U) := by
    have hopen : IsOpen (R '' U) := R.toHomeomorph.isOpenMap _ ho
    refine (open_bands hm (rotate_defSet hd R) hopen).bind ?_
    rintro W _ ⟨D,a,b,f,g,hdD,hoD,hf,hg,hcf,hcg,hfg,he,he',rfl⟩
    have hbase := whitney_base hm hp hsub ht hdD hoD hf hg
      hcf.continuousOn hcg.continuousOn he he' ih
    refine lift_band hbase hcf.continuousOn hcg.continuousOn ?_
    rintro X hx ⟨hdx,hw,hf',hg'⟩
    exact ⟨band_def hm hdx a b hf hg,
      whitney_bands hw hf' hg' (fun ha hb x h ↦ hfg ha hb x (hx h))⟩
  have hi : R.symm '' (R '' U) = U := by
    rw [image_image]
    simp
  exact hi ▸ rotate_dense hgoal R.symm

#print axioms directed_whitney

end DefinableGradient.Cover
