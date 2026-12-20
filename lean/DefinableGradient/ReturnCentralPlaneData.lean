module

public import DefinableGradient.ReturnCentralGroup

/-! # The joint map on the transverse plane -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Central
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

open WithLp
variable {m k : ℕ} {P D : Set (Point m × ℝ)} {ρ γ : ℝ}
  {H χ : (Point m × ℝ) × ℝ → ℝ} {e μ : Point m × ℝ → ℝ}
  {E : Set (Point m)} {a : Point m → ℝ} {σ : Point m × ℝ → Point k}
local notation "A₀" => rootDomain P D ρ H e
local notation "T₀" => (Ioo (0 : ℝ) ρ)

/-- Lemma 6.4 (nri:central, eq:central-partials). Compose with the
linear regrouping of the radial and label coordinates. The bound on σ
and the interval (0,ρ) for χ bound the whole image. -/
theorem upsilon_data (hs : D ⊆ E ×ˢ Ioo 0 1)
    (hσ : ContDiffOn ℝ 2 σ (E ×ˢ Ioo 0 1))
    (hb : Bornology.IsBounded (σ '' (E ×ˢ Ioo 0 1)))
    (hχ : ContDiffOn ℝ 2 χ A₀) (hm : MapsTo χ A₀ T₀) :
    ContDiffOn ℝ 1 (upsilon σ χ ∘ regroup m) (regroup m ⁻¹' A₀) ∧
      Bornology.IsBounded ((upsilon σ χ ∘ regroup m) '' (regroup m ⁻¹' A₀)) := by
  have hσ' : ContDiffOn ℝ 2
      (fun z : (Point m × ℝ) × ℝ ↦ σ (z.1.1,z.2)) A₀ :=
    hσ.comp (contDiffOn_fst.fst.prodMk contDiffOn_snd) (fun _ h ↦ hs h.2.1)
  have hχ' := Barrier.scalarIsometry.toContinuousLinearMap.contDiff.comp_contDiffOn hχ
  have hu : ContDiffOn ℝ 2 (upsilon σ χ) A₀ :=
    (unpack k 1).symm.contDiff.comp_contDiffOn (hσ'.prodMk hχ')
  refine ⟨(hu.of_le (by norm_num)).comp (regroup m).contDiff.contDiffOn
    (fun _ h ↦ h),?_⟩
  obtain ⟨M,hM⟩ := hb.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨M + ρ,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have hx : regroup m z ∈ A₀ := hz
  have ht : ‖singletonCoord (χ (regroup m z))‖ ≤ ρ := by
    change ‖Barrier.scalarIsometry _‖ ≤ _
    rw [Barrier.scalarIsometry.norm_map,Real.norm_of_nonneg (hm hx).1.le]
    exact (hm hx).2.le
  exact (DiskMetric.cat_bound _ _).trans
    (add_le_add (hM _ (mem_image_of_mem σ (hs hx.2.1))) ht)

/-- Lemma 6.4 (nri:central, eq:central-transverse). Linear decomposition
of the transverse direction gives the two ordinary partial derivatives
of the implicit label. -/
theorem plane_derivative {z : Point m × Point 2}
    (hχ : DifferentiableAt ℝ χ (regroup m z)) (w : Point 2) :
    fderiv ℝ (fun u ↦ χ (regroup m (z.1,u))) z.2 w =
      w 0 * deriv (fun r ↦ χ ((z.1,r),z.2 1)) (z.2 0) +
      w 1 * deriv (fun v ↦ χ ((z.1,z.2 0),v)) (z.2 1) := by
  have hh := hχ.hasFDerivAt
  have hp := (regroup m).hasFDerivAt.comp z.2
    ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
  have ht₀ : HasDerivAt (fun r ↦ ((z.1,r),z.2 1)) ((0,1),0) (z.2 0) :=
    ((hasDerivAt_const _ z.1).prodMk (hasDerivAt_id' _)).prodMk (hasDerivAt_const _ (z.2 1))
  have ht₁ : HasDerivAt (fun v ↦ ((z.1,z.2 0),v)) ((0,0),1) (z.2 1) :=
    (hasDerivAt_const _ (z.1,z.2 0)).prodMk (hasDerivAt_id' _)
  have h₀ := hh.comp_hasDerivAt (z.2 0) ht₀
  have h₁ := hh.comp_hasDerivAt (z.2 1) ht₁
  have h : fderiv ℝ (fun u ↦ χ (regroup m (z.1,u))) z.2 w =
      fderiv ℝ χ (regroup m z) ((0,w 0),w 1) :=
    DFunLike.congr_fun (hh.comp z.2 hp).fderiv w
  rw [h]
  have hw : (((0 : Point m),w 0),w 1) =
      w 0 • (((0 : Point m),(1 : ℝ)),(0 : ℝ)) +
      w 1 • (((0 : Point m),(0 : ℝ)),(1 : ℝ)) := by
    ext <;> simp
  rw [hw,map_add,map_smul,map_smul]
  exact congrArg₂ (· + ·) (congrArg (w 0 * ·) h₀.deriv.symm) (congrArg (w 1 * ·) h₁.deriv.symm)

#print axioms upsilon_data
#print axioms plane_derivative

end DefinableGradient.Return.Central
