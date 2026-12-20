module

public import DefinableGradient.KPFamily
public import DefinableGradient.ArcDef
import Mathlib.Topology.Order.IntermediateValue

/-! # One-dimensional open pieces for the instance of KP Proposition 1.4 -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace DefinableGradient.KP

/-- Lemma 2.37 (pre:cover). An open interval with possibly infinite ends
is an L-regular band over the point. -/
theorem line_interval_band {I : Set ℝ} (ho : IsOpen I) (hc : Convex ℝ I) (hn : I.Nonempty) :
    Band 0 (univ : Set (Point 0)) (fun _ ↦ I) := by
  have h (a : ℝ) : Height 0 (univ : Set (Point 0)) (fun _ ↦ a) :=
    ⟨contDiffOn_const, fun x _ ↦ ⟨0, (hasFDerivAt_const a x).hasFDerivWithinAt, by simp⟩⟩
  have hi (x : ℝ) (hx : x ∈ I) :
      (BddBelow I → sInf I < x) ∧ (BddAbove I → x < sSup I) := by
    obtain ⟨a,b,hx',hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
    obtain ⟨l,hl,hlx⟩ := exists_between hx'.1
    obtain ⟨r,hxr,hr⟩ := exists_between hx'.2
    exact ⟨fun hb ↦ (csInf_le hb (hab ⟨hl,hlx.trans hx'.2⟩)).trans_lt hlx,
      fun ha ↦ hxr.trans_le (le_csSup ha (hab ⟨hx'.1.trans hxr,hr⟩))⟩
  have hj : IsConnected I := ⟨hn,hc.isPreconnected⟩
  by_cases hb : BddBelow I <;> by_cases ha : BddAbove I
  · have he : I = Ioo (sInf I) (sSup I) := Subset.antisymm
      (fun x hx ↦ ⟨(hi x hx).1 hb,(hi x hx).2 ha⟩) (hj.Ioo_csInf_csSup_subset hb ha)
    obtain ⟨x,hx⟩ := hn
    have hlt := (hi x hx).1 hb |>.trans ((hi x hx).2 ha)
    rw [he]
    exact .between (h _) (h _) (fun _ _ ↦ hlt)
  · have he : I = Ioi (sInf I) := Subset.antisymm
      (fun x hx ↦ (hi x hx).1 hb) (hc.isPreconnected.Ioi_csInf_subset hb ha)
    rw [he]
    exact .above (h _)
  · have he : I = Iio (sSup I) := Subset.antisymm
      (fun x hx ↦ (hi x hx).2 ha) (hc.isPreconnected.Iio_csSup_subset hb ha)
    rw [he]
    exact .below (h _)
  · rw [hc.isPreconnected.eq_univ_of_unbounded hb ha]
    exact .full

/-- Lemma 2.37 (pre:cover). Identify the standard band with the corresponding
convex open subset of one-dimensional Euclidean space. -/
theorem interval_piece {S : OMinimal} {W : Set (Point 1)} (hd : S.DefSet W)
    (ho : IsOpen W) (hc : Convex ℝ W) (hn : W.Nonempty) : Piece S W := by
  let I := singletonCoord ⁻¹' W
  have h (z : Point 1) : singletonCoord (z 0) = z := by
    ext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  have hop : IsOpen I := ho.preimage (show Continuous singletonCoord by
    unfold singletonCoord
    fun_prop)
  have hcv : Convex ℝ I := fun _ hx _ hy _ _ ha hb hab ↦ hc hx hy ha hb hab
  have hne : I.Nonempty := by
    obtain ⟨z,hz⟩ := hn
    exact ⟨z 0,show singletonCoord (z 0) ∈ W by rwa [h]⟩
  have he (x : Point 0) (t : ℝ) : concatenate x (singletonCoord t) = singletonCoord t := by
    ext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  have heq : (LinearIsometryEquiv.refl ℝ (Point 1)) '' W =
      {z | ∃ x ∈ (univ : Set (Point 0)), ∃ t ∈ I, z = concatenate x (singletonCoord t)} := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨0,trivial,z 0,show singletonCoord (z 0) ∈ W by rwa [h],
        (h z).symm.trans (he 0 (z 0)).symm⟩
    · rintro _ ⟨x,_,t,ht,rfl⟩
      exact ⟨singletonCoord t,ht,(he x t).symm⟩
  refine ⟨hd,hn,LinearIsometryEquiv.refl ℝ _,0,1,?_⟩
  rw [heq]
  exact .band .point (line_interval_band hop hcv hne)

/-- Lemma 2.37 (pre:cover). Take the nonempty interiors of the finite
convex family supplied by o-minimality. Their union is dense in the open set. -/
theorem line_dense (S : OMinimal) (U : Set (Point 1)) (hd : S.DefSet U) (ho : IsOpen U) :
    Cover.DensePieces (fun A ↦ Piece S A) U := by
  obtain ⟨T,hT,hc,heq⟩ := S.line ((S.defSet_pos one_pos _).mp hd)
  let _ := hT.to_subtype
  let F (I : T) := singletonCoord '' I.val
  have hdef (I : T) : S.DefSet (F I) := Arc.real_range S (hc _ I.property)
  have hconv (I : T) : Convex ℝ (F I) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
    exact ⟨_,hc _ I.property hx hy ha hb hab,rfl⟩
  have hs (I : T) : F I ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    exact (show x ∈ singletonCoord ⁻¹' U by rw [← heq]; exact ⟨I.val,I.property,hx⟩)
  have hu (x : Point 1) (hx : x ∈ U) : ∃ I : T, x ∈ F I := by
    have he : singletonCoord (x 0) = x := by ext i; rw [Fin.fin_one_eq_zero i]; rfl
    have h : x 0 ∈ ⋃₀ T := by rw [heq,mem_preimage,he]; exact hx
    obtain ⟨I,hI,ht⟩ := h
    exact ⟨⟨I,hI⟩,x 0,ht,he⟩
  obtain ⟨P,hP,h,hdense⟩ := Cover.interior_cover ho hdef hs hu
  refine ⟨{W ∈ P | W.Nonempty},hP.sep _,?_,hdense.trans (closure_mono ?_)⟩
  · rintro W ⟨hw,hn⟩
    obtain ⟨hsub,I,rfl⟩ := h W hw
    exact ⟨hsub, interval_piece (S.interior_def (hdef I)) isOpen_interior
      (hconv I).interior hn⟩
  · rintro z ⟨W,hw,hz⟩
    exact ⟨W,⟨hw,z,hz⟩,hz⟩

#print axioms line_interval_band
#print axioms interval_piece
#print axioms line_dense

end DefinableGradient.KP
