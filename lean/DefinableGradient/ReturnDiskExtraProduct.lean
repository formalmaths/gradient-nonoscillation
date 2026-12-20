module

public import DefinableGradient.ReturnDiskExtraSelection

/-! # The radial product rule in the extra list -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.DiskWork
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

variable (C : Anchored) {q : ℕ} {Z : Point C.m → Point q} {W N : Set (Point C.m)}
    {y : Point C.m} {R ε : ℝ}
local notation "𝓘" => Icc (1 / 2 : ℝ) 1

/-- Lemma 6.5 (lem:return-work, nri:extra). The first q coordinates
of the differential of the extra list give the observed differential. -/
theorem first_extra (hp : DifferentiableAt ℝ (extra C Z) (y, R)) (v : Point C.m × ℝ) :
    ‖fderiv ℝ (Z ∘ diskFoot C) (y, R) v‖ ≤ ‖fderiv ℝ (extra C Z) (y, R) v‖ := by
  let P := (ContinuousLinearMap.fst ℝ _ _).comp (unpack q 1).toContinuousLinearMap
  have he : Z ∘ diskFoot C = P ∘ extra C Z := by
    funext p
    exact (fstCoord_concat _ _).symm
  rw [he,(P.hasFDerivAt.comp (y,R) hp.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
  let w := fderiv ℝ (extra C Z) (y,R) v
  have h := Fourth.norm_first (fstCoord q 1 w) (Formula.last q 1 w)
  rw [split_coords] at h
  exact h

/-- Lemma 6.5 (lem:return-work, nri:extra). Use the product identity
for the rescaled radius near the point, differentiate it, and subtract
the last coordinate of the direction. -/
theorem last_extra (hy : y ∈ C.W) (hr : R ∈ 𝓘)
    (hp : DifferentiableAt ℝ (extra C Z) (y, R)) (v : Point C.m × ℝ) :
    fderiv ℝ ((fun z : Point C.m × ℝ ↦ (C.a z.1)⁻¹ * z.2) ∘ C.ζ) (y, R) v - v.2 =
      R * (fderiv ℝ (extra C Z) (y, R) v) (Fin.last q) +
        (extra C Z (y, R) (Fin.last q) - 1) * v.2 := by
  let P : Point (q+1) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last q)
  let u := (fun z : Point C.m × ℝ ↦ (C.a z.1)⁻¹ * z.2)
  have hI : IsOpen C.I := by rw [C.interval]; exact isOpen_Ioo
  have hi : (y,R) ∈ C.W ×ˢ (C.I ∩ Ioi (0 : ℝ)) :=
    ⟨hy,radius_mem C hr,lt_of_lt_of_le (by norm_num) hr.1⟩
  have he : (u ∘ C.ζ) =ᶠ[𝓝 (y,R)] fun z ↦ z.2 * P (extra C Z z) := by
    filter_upwards [(C.baseW.2.prod (hI.inter isOpen_Ioi)).mem_nhds hi] with z hz
    change (C.a (C.ζ (z.1,z.2)).1)⁻¹ * (C.ζ (z.1,z.2)).2 =
      z.2 * extra C Z z (Fin.last q)
    rw [C.radial.2 _ hz.1 _ hz.2.1,extra_last]
    change (C.a (diskFoot C z))⁻¹ * (C.a z.1 * z.2) = _
    ring
  have hh := ((ContinuousLinearMap.snd ℝ (Point C.m) ℝ).hasFDerivAt (x := (y,R))).mul
    (P.hasFDerivAt.comp (y,R) hp.hasFDerivAt)
  have h := hh.congr_of_eventuallyEq he
  rw [h.fderiv]
  change R * (fderiv ℝ (extra C Z) (y,R) v) (Fin.last q) +
    extra C Z (y,R) (Fin.last q) * v.2 - v.2 = _
  ring

#print axioms first_extra
#print axioms last_extra

end DefinableGradient.Return.DiskWork
