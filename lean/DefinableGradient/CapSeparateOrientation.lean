module

public import DefinableGradient.CapSeparateInterior

/-! # Orientation of the active rows at the two exits -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Separation
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar
variable (D : HessianData) {y : Point (D.C.m + 1)} {s r lam a b : ℝ}
  {z : Fin 2 → Point D.C.k} {p : ℝ × ℝ}

/-- Lemma 5.19 (nri:separator, eq:cap-orient). Choose a maximizing row
at each exit. Its absolute value has nonzero derivative by the height
test. The slopes from the interior give opposite strict signs. -/
theorem orientation (hl : lam ∈ Ioo D.b (2 * D.b))
    (hreg : ∀ s ∈ Ioo 0 D.radius, ∀ j, |D.φ j y s| = lam → D.reg y s j)
    (ha : 0 < a) (hab : a < b) (hb : b < D.radius)
    (hi : Ioo a b ⊆ {s ∈ Ioo 0 D.radius | D.ratio y s < lam})
    (he : D.ratio y a = lam) (hf : D.ratio y b = lam) :
    ∃ j k, |D.φ j y a| = lam ∧ |D.φ k y b| = lam ∧
      deriv (fun t ↦ |D.φ j y t|) a < 0 ∧ 0 < deriv (fun t ↦ |D.φ k y t|) b := by
  have hm (s : ℝ) : ∃ j, |D.φ j y s| = D.ratio y s :=
    exists_eq_ciSup_of_finite (f := fun j ↦ |D.φ j y s|)
  obtain ⟨j,hj⟩ := hm a
  obtain ⟨k,hk⟩ := hm b
  have hnj := exit_nonzero D y a j hj (he.symm ▸ Ioo_subset_Icc_self hl)
    (hreg a ⟨ha,hab.trans hb⟩ j (hj.trans he))
  have hnk := exit_nonzero D y b k hk (hf.symm ▸ Ioo_subset_Icc_self hl)
    (hreg b ⟨ha.trans hab,hb⟩ k (hk.trans hf))
  have hlt (i : Fin (D.C.m + 1)) (s : ℝ) (hs : s ∈ Ioo a b) : |D.φ i y s| < lam := by
    have hle : |D.φ i y s| ≤ D.ratio y s :=
      le_csSup (finite_range _).bddAbove (mem_range_self i)
    exact hle.trans_lt (hi hs).2
  refine ⟨j,k,hj.trans he,hk.trans hf,lt_of_le_of_ne ?_ hnj,lt_of_le_of_ne ?_ hnk.symm⟩
  · have hd := (differentiableAt_of_deriv_ne_zero hnj).hasDerivAt.tendsto_slope
    apply le_of_tendsto (hd.mono_left (nhdsGT_le_nhdsNE a))
    filter_upwards [Ioo_mem_nhdsGT hab] with s hs
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((hlt j s hs).le.trans_eq (hj.trans he).symm)) (sub_nonneg.mpr hs.1.le)
  · have hd := (differentiableAt_of_deriv_ne_zero hnk).hasDerivAt.tendsto_slope
    apply ge_of_tendsto (hd.mono_left (nhdsLT_le_nhdsNE b))
    filter_upwards [Ioo_mem_nhdsLT hab] with s hs
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr ((hlt k s hs).le.trans_eq (hk.trans hf).symm))
      (sub_nonpos.mpr hs.2.le)

/-- Lemma 5.19 (nri:separator, eq:cap-orient). Apply Lemma 5.18 with
the two maximizing rows and the two signs just computed. -/
theorem signed_exits (hdetect : DetectionStatement) (hy : y ∈ D.B)
    (hl : lam ∈ Ioo D.b (2 * D.b))
    (hreg : ∀ s ∈ Ioo 0 D.radius, ∀ j, |D.φ j y s| = lam → D.reg y s j)
    (ha : 0 < a) (hab : a < b) (hb : b < D.radius)
    (hi : Ioo a b ⊆ {s ∈ Ioo 0 D.radius | D.ratio y s < lam})
    (he : ∀ s ∈ ({a,b} : Set ℝ) ∩ Ioo 0 D.radius, D.ratio y s = lam) :
    a ∈ D.signSet (-1) y ∧ b ∈ D.signSet 1 y := by
  have ha' : a ∈ Ioo 0 D.radius := ⟨ha,hab.trans hb⟩
  have hb' : b ∈ Ioo 0 D.radius := ⟨ha.trans hab,hb⟩
  have he' := he a ⟨by simp,ha'⟩
  have hf' := he b ⟨by simp,hb'⟩
  obtain ⟨j,k,hj,hk,hdj,hdk⟩ := orientation D hl hreg ha hab hb hi he' hf'
  have h₀ := (hdetect D y hy a ha' j (hj.trans he'.symm) (he'.symm ▸ Ioo_subset_Icc_self hl)
    (hreg a ha' j hj)).2
  have h₁ := (hdetect D y hy b hb' k (hk.trans hf'.symm) (hf'.symm ▸ Ioo_subset_Icc_self hl)
    (hreg b hb' k hk)).2
  rw [Real.sign_of_neg hdj] at h₀
  rw [Real.sign_of_pos hdk] at h₁
  exact ⟨h₀,h₁⟩

#print axioms orientation
#print axioms signed_exits

end DefinableGradient.Bands.Separation
