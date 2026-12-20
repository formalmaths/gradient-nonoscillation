module

public import DefinableGradient.ReturnExclusionRoot
public import DefinableGradient.ExteriorVisitDisk
public import DefinableGradient.ReturnDiskFootData
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), the unit disk and the closed width ball -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data)

open NormalChart.Foot

/-- Proposition 6.8 (prop:return), the data of Setting 3.12 for K = 1,
so the open disk has radius two and its axis is the first coordinate. -/
def unitDisk (D : Width) : Disk :=
  let w := fun ν : Jet D.m D.k ↦ ν.2.1⁻¹ • (D.P ν.2.2.2.2 - D.P ν.1)
  let Γ := fun ν : Jet D.m D.k ↦ (2 : ℝ)⁻¹ *
    (1 - ‖ν.2.2.2.1‖ ^ 2 - ⟪w ν,toEuclideanLin (D.M (D.P ν.1)) (w ν)⟫)
  { toWidth := D
    K := 1
    hK := le_rfl
    D := Metric.ball 0 2
    disk := by norm_num
    e := WithLp.toLp 2 (fun i ↦ if i.val = 0 then 1 else 0)
    axis := fun _ ↦ rfl
    𝓜 := D.M ∘ D.P
    frozen := fun _ _ ↦ rfl
    G := fun y ↦ D.g y + vecMulVec (gradient D.a y).ofLp (gradient D.a y).ofLp
    metricG := fun _ _ ↦ rfl
    𝓥 := D.U ×ˢ Ioi 0 ×ˢ univ ×ˢ univ ×ˢ D.U
    jetDomain := rfl
    𝓦 := w
    Γ := Γ
    𝓡 := fun ν ↦ toEuclideanLin ((jacobian D.P ν.1)ᵀ * D.M (D.P ν.1)) (w ν) -
      Γ ν • ν.2.2.1
    jet := fun _ _ _ _ _ _ ↦ ⟨rfl,rfl,rfl⟩ }

#print axioms unitDisk

/-- Proposition 6.8 (prop:return), eq:return-chart. Apply the
construction of Lemma 3.13, retaining the closed ball inclusion
from its reserve step, as well as the angular identity and regularity
of θ before bundling its witnesses into Setting 3.14. -/
theorem chart_exists (D : Width) :
    ∃ A : Anchored, A.toDisk = unitDisk D ∧
      (∀ x ∈ A.W, Metric.closedBall x (A.a x) ⊆ A.U) ∧
      (∀ y ∈ A.W, ∀ z ∈ A.D, A.b (y, z) = A.b (y, ‖z‖ • A.e)) ∧
      ContDiffOn ℝ 2 A.θ (A.W ×ˢ A.D) ∧
      DefPairMap A.S (A.W ×ˢ A.D) (fun z ↦ concatenate (A.θ z).1 (A.θ z).2) := by
  let C := unitDisk D
  let ι := fun ν : Point C.m × Point C.k × Point C.m ↦
    (ν.1,C.a ν.1,gradient C.a ν.1,ν.2.1,ν.2.2)
  have hi : ∀ y ∈ C.U, ∀ z, ∀ u ∈ C.U, ι (y,z,u) = (y,C.a y,gradient C.a y,z,u) :=
    fun _ _ _ _ _ ↦ rfl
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
  have hball (y) (hy : y ∈ A) : Metric.closedBall y (C.a y) ⊆ C.U := by
    intro u hu
    rw [Metric.mem_closedBall,dist_eq_norm] at hu
    exact hW.1 (hY ((hr y hy).1 u hu).1)
  refine ⟨WidthVisits.anchorFrom C H A ⟨hA,hopen⟩ (phi C ψ) (theta C ψ) (C.Φ ∘ theta C ψ)
    ?anchor,rfl,hball,fun y hy z hz ↦ (hang y (hAW hy) z (disk_subset C hz)).1,hc₂,hd₂⟩
  exact ⟨
    ⟨hc₁,fun _ hx ↦ (C.tube.1 (hm hx)).1,hd₁⟩,⟨hc₂,hm,hd₂⟩,⟨hc₃,C.chart.2.2.1.comp hm,hd₃⟩,
    fun y hy z hz ↦ (hroot y hy z hz).1,fun y hy z hz ↦ (hroot y hy z hz).2,
    fun _ _ _ _ ↦ ⟨rfl,rfl⟩,⟨hiθ,hiΛ⟩,hop,hinv,
    fun y hy ↦ (parts C (hcoeff y (hAW hy))).2.2.2,
    fun y hy z hz ↦ (hang y (hAW hy) z (disk_subset C hz)).1,
    fun y hy z hz ↦ ⟨(hang y (hAW hy) z (disk_subset C hz)).2,hside y hy z hz⟩,
    hest,hcov,htype⟩

#print axioms chart_exists

end DefinableGradient.Polar.Exclusion
