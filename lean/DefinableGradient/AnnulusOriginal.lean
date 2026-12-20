module

public import DefinableGradient.AnnulusGradient

/-! # Choice of a width for prescribed polar observations -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Annulus

/-- Lemma 4.9 (lem:annulus-transfer), all six parts. Choose the width
for the full prescribed test, remove the bad bases and restrict the
visits. Append the normalized ratio and obtain every derivative bound
and the division identity for any C¹ representative of the ratio. -/
theorem annulus_original : AnnulusStatement := by
  intro C D hD E hE q O hO ho j hj hb hd
  let V := O ∩ Polar.smallDomain C
  obtain ⟨hV,hbV,hoV,hbφ,hdφ,hcφ⟩ := input_data C hO ho hj hb hd
  let Z := {y ∈ E ∩ V | ∀ i, Lift.last y * ‖dObs (input C j) i y‖ < 1 / 2}
  have hZ : Z ∈ C.polarFamily := tests C hE hV hoV hbφ hdφ hcφ
  obtain ⟨a,ha,H,hH,hbuf,hr⟩ := buffer C hD hZ
  have hlim := (WidthVisits.access C ha).2
  obtain ⟨A,hA,hoA,hc,W,hW,hoW,hw,hw'⟩ := ready C ha hH hbuf hr hZ
  have hs : W ⊆ A := hw.trans sdiff_subset
  let Y := V ∩ cylinder A (Ioo 0 1)
  obtain ⟨hbY,hoY,hdY⟩ := domain C hV hoV hbV hA hoA
  have hY : Y ⊆ V := inter_subset_left
  have hp (y) (hy : y ∈ Y) : 0 < a (base y) := ha.1.1 _ (hA.1 hy.2.1)
  have hy (b) (h : b ∈ W) (v) (hv : v ∈ Icc (3/5 : ℝ) (9/10)) :
      pair b (v * a b) ∈ Z ∩ Y := by
    have hz := (hw' b h).2 v hv
    have hv' := hz.1.2
    refine ⟨hz,hv',?_,hv'.2.1.2,hv'.2.2⟩
    rw [(projections _ _).1]
    exact hs h
  have hℓ : 0 < length C q := Nat.add_pos_right _ q.pos
  obtain ⟨hu,hbF,hdF,hcF⟩ := list_data C ha hA hc hdY (j := j) inter_subset_right
    ⟨hbφ.subset (image_mono hY),C.S.defMap_subset (Nat.succ_pos _) hℓ hdφ hdY hY,hcφ.mono hY⟩
  refine ⟨a,ha,_,C.time.inter hH hW.2.2,W,hW,A,hA,Y,list C j a,hoW,hoA,hbY,hoY,hdY,
    fun _ h ↦ ⟨h.1.1,h.2⟩,hbF,hdF,hcF,hs,inter_subset_right,hc,
    ⟨fun _ h ↦ (hbuf ⟨h.1.1,h.2⟩).1,hr⟩,hlim,?_,fun _ _ ↦ rfl,?_,
    division C j a hoY hp _ (fun _ _ ↦ rfl)⟩
  · intro b h v hv
    have h' := hy b h v hv
    exact ⟨h'.1.1.1,h'.2⟩
  intro b h v hv
  have h' := hy b h v hv
  exact gradient_bound C hoY hp hu h'.2 (ha.1.1 _ (hW.1 h))
    ((hc.contDiffAt (hoA.mem_nhds (hs h))).differentiableAt (by norm_num))
    (hw' b h).1 hv h'.1.2

#print axioms annulus_original

end DefinableGradient.Lift
