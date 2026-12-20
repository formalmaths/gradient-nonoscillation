module

public import DefinableGradient.ReturnDiskExtraBound
public import DefinableGradient.ReturnDiskFoot

/-! # The additional observations along the radial axis -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.DiskWork
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

variable (C : Anchored) {q : ℕ} {Z : Point C.m → Point q} {W N : Set (Point C.m)}
    {y : Point C.m} {R ε : ℝ}
local notation "𝓘" => Icc (1 / 2 : ℝ) 1

/-- Lemma 6.5 (lem:return-work, nri:extra). Choose a single bounded
definable C² map on the retained open member. For each error tolerance
intersect that member with the late set from the extra list estimate. -/
theorem extra_rows (hq : 0 < q) (hW : W ∈ C.family) (ho : IsOpen W)
    (hc : ContDiffOn ℝ 1 Z W) (hb : Bornology.IsBounded (Z '' W)) (hd : C.S.DefMap W Z) :
    ∃ E ∈ C.family, IsOpen E ∧ E ⊆ C.W ∧ E ×ˢ 𝓘 ⊆ extraDomain C W ∧
      ∃ (l : ℕ+) (χ : Point C.m → Point l), Bornology.IsBounded (χ '' E) ∧
        C.S.DefMap E χ ∧ ContDiffOn ℝ 2 χ E ∧
        ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ F ∈ C.family, F ⊆ E ∧
        ∀ y ∈ F, ∀ R ∈ 𝓘, ∀ v : Point C.m × ℝ,
          ‖fderiv ℝ (Z ∘ diskFoot C) (y, R) v‖ +
            |fderiv ℝ ((fun z : Point C.m × ℝ ↦ (C.a z.1)⁻¹ * z.2) ∘ C.ζ) (y, R) v - v.2| ≤
          8 * C.m * Real.sqrt (q + 1 : ℝ) * ‖fderiv ℝ χ y v.1‖ + ε * |v.2| := by
  obtain ⟨hD,hDd,hP,hPc,N,hn,hN,hNW,hs,hb',hr,hsmall⟩ :=
    extra_small C hq hW ho hc hb hd
  obtain ⟨E,he,hE,hes,l,χ,hχb,hχd,hχc,hχ⟩ :=
    extra_selection C hD hDd hP hPc hn hN hs hb' hr
  refine ⟨E,he,hE,hes.trans hNW,(prod_mono_left hes).trans hs,l,χ,hχb,hχd,hχc,?_⟩
  intro ε hε
  obtain ⟨V,hV,hv⟩ := hsmall (ε / 2) (half_pos hε.1)
  refine ⟨E ∩ V,C.toWidth.complete_family.inter_mem he hV,inter_subset_left,?_⟩
  intro y hy R hR
  have h : (y,R) ∈ extraDomain C W := hs ⟨hes hy.1,hR⟩
  exact extra_directional C (hNW (hes hy.1)) hR
    ((hPc.contDiffAt (hD.mem_nhds h)).differentiableAt one_ne_zero)
    (hχ y hy.1 R hR) (hv y (hes hy.1) R hR hy.2)

#print axioms extra_rows

end DefinableGradient.Return.DiskWork
