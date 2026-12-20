module

public import DefinableGradient.FootCover
public import DefinableGradient.FootInverse

/-! # A change of base that fixes the unit boundary -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart
open Foot

/-- Lemma 3.13 (nri:glorder:dual). Use the same
solution for all twelve clauses, retaining the larger domain for the
fixed-displacement estimates in injectivity and coverage. -/
theorem change_base_original : ChangeBaseStatement := by
  intro C ι hι
  have hi : ∀ y ∈ C.U, ∀ z, ∀ u ∈ C.U, ι (y,z,u) = (y,C.a y,gradient C.a y,z,u) :=
    fun y hy z u hu ↦ hι y hy u hu z
  obtain ⟨H,hH,V,_,_,hV,hb,W,hW,ho,hWV,ψ,hψ,hc,hsol⟩ := solution C ι hi
  have hs := hWV.trans hV
  have hq (x) (hx : x ∈ W ×ˢ enlarged C) := (hsol x hx).2
  have hu (x) (hx : x ∈ W ×ˢ enlarged C) : ψ x ∈ closedUnit C := by
    rw [closedUnit,Metric.mem_closedBall,dist_zero_right]
    have hh := (hq x hx).2
    exact (hh.1.trans hh.2.1).trans (by norm_num)
  have hang (y) (hy : y ∈ W) (z) (hz : z ∈ enlarged C) :=
    angular C ι hi hs (fun x hx ↦ (hq x hx).1) hu hy hz
  have hcoeff (y) (hy : y ∈ W) := hb y (hWV hy)
  obtain ⟨Y,_,_,hY,hfix,A,hA,hopen,hAY,hr⟩ :=
    reserve C ι hi hW ho hcoeff hH hs hc hq
  have hAW := hAY.trans hY
  have hm : MapsTo (theta C ψ) (A ×ˢ C.D) C.T := fun x hx ↦ (hr x.1 hx.1).2.1 x.2 hx.2
  have hroot (y) (hy : y ∈ A) (z) (hz : z ∈ C.D) := by
    have h := hq (y,z) ⟨hAW hy,disk_subset C hz⟩
    exact unique_foot C ι hi (hs (hAW hy)) hz h.1 (h.2.1.trans h.2.2.1) h.2.2.2.1
  have hside (y) (hy : y ∈ A) (z) (hz : z ∈ C.D) :=
    sides C ψ (hA.1 hy) (hang _ (hAW hy)) (hr _ hy).2.1 (hr _ hy).2.2 hz
  have hiθ := theta_injective C ψ hW.1 ho hc hY hfix hAY (fun y hy ↦ (hr y hy).1)
  obtain ⟨hd₁,hd₂,hd₃⟩ := coordinate_graphs C ψ hW.1 hψ hA hAW hm
  obtain ⟨hc₁,hc₂,hc₃⟩ := coordinate_smooth C ψ hW.1 hc hAW hm
  obtain ⟨hiΛ,hop,hinv⟩ := coordinate_inverse C ψ hopen hm hc₂ hc₃ hiθ
    (fun _ hx ↦ theta_det C ψ hW.1 ho hc hY hfix (hAY hx.1) hx.2)
  have hest := uniform_base C ι hi hW ho hcoeff hH hs hc hq hA
  have htype := transfer C ψ hA (fun y hy ↦ hfix y (hAY hy)) hest
  have hcov := Foot.cover C ψ hW.1 ho hc hY hfix hA hAY
  exact ⟨H,hH,A,hA,hopen,phi C ψ,theta C ψ,C.Φ ∘ theta C ψ,
    ⟨hc₁,fun _ hx ↦ (C.tube.1 (hm hx)).1,hd₁⟩,⟨hc₂,hm,hd₂⟩,⟨hc₃,C.chart.2.2.1.comp hm,hd₃⟩,
    fun y hy z hz ↦ (hroot y hy z hz).1,fun y hy z hz ↦ (hroot y hy z hz).2,
    fun _ _ _ _ ↦ ⟨rfl,rfl⟩,⟨hiθ,hiΛ⟩,hop,hinv,
    fun y hy ↦ (parts C (hcoeff y (hAW hy))).2.2.2,
    fun y hy z hz ↦ (hang y (hAW hy) z (disk_subset C hz)).1,
    fun y hy z hz ↦ ⟨(hang y (hAW hy) z (disk_subset C hz)).2,hside y hy z hz⟩,
    hest,hcov,htype⟩

#print axioms change_base_original
end DefinableGradient.NormalChart
