module

public import DefinableGradient.ReturnExclusionSmoothSlice

/-! # Smoothness on a ball in the packed energy coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

namespace Smooth
variable {m : ℕ} {Z : Set (Point m × ℝ)} {S : Point m × ℝ → ℝ}
  {f : Point (m + 1) → ℝ} {z : Point m × ℝ}

/-- Proposition 6.8 (prop:return, eq:return-smooth-domain). On a
smooth attained neighborhood, the derivative of any extension in a
packed direction equals the corresponding original derivative. -/
theorem along (he : ∀ x ∈ Z, f (Cap.pair x) = S x)
    {O : Set (Point m × ℝ)} (hs : O ⊆ Z) (ho : IsOpen O) (hz : z ∈ O)
    (hc : ContDiffOn ℝ 2 S O) (d : Point m × ℝ) :
    deriv (fun t : ℝ ↦ f (Cap.pair z + t • Cap.pair d)) 0 = fderiv ℝ S z d := by
  let T := (Cover.patchSplit m).symm
  have h₁ : HasDerivAt (fun t : ℝ ↦ z + t • d) d 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add z
  have h₂ : HasFDerivAt S (fderiv ℝ S z) (z + (0 : ℝ) • d) := by
    rw [zero_smul,add_zero]
    exact ((hc.contDiffAt (ho.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
  apply HasDerivAt.deriv
  apply (h₂.comp_hasDerivAt 0 h₁).congr_of_eventuallyEq
  have h : z + (0 : ℝ) • d ∈ O := by simpa using hz
  filter_upwards [h₁.continuousAt (ho.mem_nhds h)] with t ht
  change f (T z + t • T d) = S (z + t • d)
  rw [← map_smul,← map_add]
  exact he _ (hs ht)

/-- Proposition 6.8 (prop:return, eq:return-balls and eq:return-smooth-domain).
Express membership using a ball centered at the point. Its whole fiber
lies in the attained set, so the C² test is independent of the extension. -/
theorem packed_iff (he : ∀ x ∈ Z, f (Cap.pair x) = S x) :
    z ∈ smoothDomain Z S ↔
      (∃ r : ℝ, 0 < r ∧ (∀ w ∈ Metric.ball (Cap.pair z) r, readPair w ∈ Z) ∧
        ContDiffOn ℝ 2 f (Metric.ball (Cap.pair z) r)) ∧
      0 < deriv (fun t : ℝ ↦ f (Cap.pair z + t • Cap.pair ((0 : Point m), 1))) 0 := by
  have hv {O} (hs : O ⊆ Z) (ho : IsOpen O) (h : z ∈ O) (hc : ContDiffOn ℝ 2 S O) :
      deriv (fun t : ℝ ↦ f (Cap.pair z + t • Cap.pair ((0 : Point m),1))) 0 =
        deriv (fun t ↦ S (z.1,t)) z.2 :=
    (along he hs ho h hc _).trans (Levels.EnergyBands.vertical
      ((hc.contDiffAt (ho.mem_nhds h)).differentiableAt (by norm_num)))
  rw [smoothDomain_mem]
  constructor
  · rintro ⟨⟨O,hs,ho,h,hc⟩,hp⟩
    rw [hv hs ho h hc]
    have ht : IsOpen (Cap.pair '' O) := (splitHomeo m).isOpenMap _ ho
    obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp ht (Cap.pair z) (mem_image_of_mem _ h)
    have hm : MapsTo readPair (Metric.ball (Cap.pair z) r) O := by
      intro w hw
      obtain ⟨x,hx,rfl⟩ := hr' hw
      rwa [read_pair]
    refine ⟨⟨r,hr,fun w hw ↦ hs (hm hw),?_⟩,hp⟩
    apply (hc.comp (Cover.patchSplit m).contDiff.contDiffOn hm).congr
    intro w hw
    have hh := he _ (hs (hm hw))
    rw [pair_read] at hh
    exact hh
  · rintro ⟨⟨r,hr,hb,hc⟩,hp⟩
    let O := Cap.pair ⁻¹' Metric.ball (Cap.pair z) r
    have ho : IsOpen O := Metric.isOpen_ball.preimage (splitHomeo m).continuous
    have h : z ∈ O := Metric.mem_ball_self hr
    have hs : O ⊆ Z := fun x hx ↦ (read_pair x) ▸ hb _ hx
    have hh : ContDiffOn ℝ 2 S O :=
      (hc.comp (Cover.patchSplit m).symm.contDiff.contDiffOn (fun _ hx ↦ hx)).congr
        fun x hx ↦ (he x (hs hx)).symm
    exact ⟨⟨O,hs,ho,h,hh⟩,(hv hs ho h hh) ▸ hp⟩

#print axioms along
#print axioms packed_iff

end DefinableGradient.Polar.Exclusion.Smooth
