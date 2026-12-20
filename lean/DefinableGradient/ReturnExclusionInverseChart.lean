module

public import DefinableGradient.ReturnExclusionInverseDomain

/-! # Inverse function theorem on the cap band -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable {ℓ : ℕ} {Z : Set (Point ℓ × ℝ)} {V : Set (Point ℓ)} {ρ : ℝ}
  {F S : Point ℓ × ℝ → ℝ} {y : Point ℓ} {s E : ℝ}

/-- Proposition 6.8 (prop:return, eq:return-inverse-gradient).
The band map leaves the base fixed. Once two directions have the
same base, positivity of the label derivative separates their last
coordinates. -/
theorem band_nonsingular (hd : DifferentiableAt ℝ F (y, s))
    (hp : 0 < deriv (fun t ↦ F (y, t)) s) :
    Function.Injective (fderiv ℝ (fun z ↦ (z.1, F z)) (y, s)) := by
  let L := fderiv ℝ F (y,s)
  have ht : L (0,1) ≠ 0 := (Levels.EnergyBands.vertical hd).trans_ne hp.ne'
  have hr (t : ℝ) : L (0,t) = t * L (0,1) := by
    rw [show ((0 : Point ℓ),t) = t • ((0 : Point ℓ),(1 : ℝ)) by ext <;> simp,
      map_smul,smul_eq_mul]
  rw [(hasFDerivAt_fst.prodMk hd.hasFDerivAt).fderiv]
  intro x w h
  change (x.1,L x) = (w.1,L w) at h
  obtain ⟨hx,hw⟩ := Prod.mk.inj h
  refine Prod.ext hx ?_
  have he : (x.2 - w.2) * L (0,1) = 0 := by
    rw [← hr,show ((0 : Point ℓ),x.2 - w.2) = x - w from
      Prod.ext (sub_eq_zero.mpr hx).symm rfl,map_sub,hw,sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right ht)

/-- Proposition 6.8 (prop:return, eq:return-inverse-gradient). The
known inverse label makes the band map injective. Apply the inverse
function theorem and identify its inverse's last coordinate with S on
the resulting open band image. -/
theorem band_inverse (ho : IsOpen V) (hc : ContDiffOn ℝ 2 F (V ×ˢ Ioo 0 ρ))
    (hm : ∀ y ∈ V, ∀ s ∈ Ioo 0 ρ, (y, F (y, s)) ∈ Z)
    (hi : ∀ y ∈ V, ∀ s ∈ Ioo 0 ρ, 0 < deriv (fun t ↦ F (y, t)) s ∧ S (y, F (y, s)) = s) :
    let B := (fun z ↦ (z.1, F z)) '' (V ×ˢ Ioo 0 ρ)
    B ⊆ Z ∧ IsOpen B ∧ ContDiffOn ℝ 2 S B := by
  let A := V ×ˢ Ioo (0 : ℝ) ρ
  let T := fun z : Point ℓ × ℝ ↦ (z.1,F z)
  have hA : IsOpen A := ho.prod isOpen_Ioo
  have hL : LeftInvOn (fun x ↦ (x.1, S x)) T A :=
    fun z hz ↦ Prod.ext rfl (hi z.1 hz.1 z.2 hz.2).2
  have hT : ContDiffOn ℝ 2 T A := contDiffOn_fst.prodMk hc
  have hd (z) (hz : z ∈ A) : Function.Injective (fderiv ℝ T z) :=
    band_nonsingular ((hc.contDiffAt (hA.mem_nhds hz)).differentiableAt (by norm_num))
      (hi z.1 hz.1 z.2 hz.2).1
  obtain ⟨hB,g,hg,hgc⟩ := Foot.inverse_on rfl hA hL.injOn hT hd
  refine ⟨image_subset_iff.mpr (fun z hz ↦ hm z.1 hz.1 z.2 hz.2),hB,hgc.snd.congr ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (hi z.1 hz.1 z.2 hz.2).2.trans (congrArg Prod.snd (hg hz)).symm

#print axioms band_nonsingular
#print axioms band_inverse

end DefinableGradient.Polar.Exclusion
