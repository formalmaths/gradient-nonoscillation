module

public import DefinableGradient.ReturnCentralPlaneData

/-! # The transverse operator norm of the joint map -/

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

/-- Lemma 6.4 (nri:central, eq:central-transverse). Apply the triangle
inequality to the derivatives of the two components on the transverse plane. -/
theorem transverse (hs : D ⊆ E ×ˢ Ioo 0 1)
    (hσ : ContDiffOn ℝ 2 σ (E ×ˢ Ioo 0 1))
    (ho : IsOpen A₀) (hχ : ContDiffOn ℝ 2 χ A₀)
    {z : Point m × Point 2} (hz : regroup m z ∈ A₀)
    (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hb : ‖deriv (fun v ↦ σ (z.1, v)) (z.2 1)‖ ≤ 2 * (k : ℝ))
    (hr : |deriv (fun r ↦ χ ((z.1, r), z.2 1)) (z.2 0)| ≤ γ)
    (hv : |deriv (fun v ↦ χ ((z.1, z.2 0), v)) (z.2 1)| ≤ (1 + 2 * (k : ℝ)) * γ) :
    ‖fderiv ℝ (fun u ↦ upsilon σ χ (regroup m (z.1, u))) z.2‖ ≤ 2 + 4 * (k : ℝ) := by
  have hd := (hχ.contDiffAt (ho.mem_nhds hz)).differentiableAt (by norm_num)
  have hm : (z.1, z.2 1) ∈ E ×ˢ Ioo (0 : ℝ) 1 := hs hz.2.1
  have hc : ContDiffOn ℝ 2 (fun t ↦ σ (z.1, t)) (Ioo (0 : ℝ) 1) :=
    hσ.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ h ↦ ⟨hm.1,h⟩)
  have hf := (hc.contDiffAt (isOpen_Ioo.mem_nhds hm.2)).differentiableAt (by norm_num)
  let p : Point 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hF := hf.hasDerivAt.hasFDerivAt.comp z.2 (p.hasFDerivAt (x := z.2))
  let g := fun u : Point 2 ↦ χ (regroup m (z.1, u))
  have hg : DifferentiableAt ℝ g z.2 := hd.comp z.2 ((regroup m).differentiableAt.comp z.2
    ((differentiableAt_const z.1).prodMk differentiableAt_id))
  have hG := Barrier.scalarIsometry.toContinuousLinearMap.hasFDerivAt.comp z.2 hg.hasFDerivAt
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have he : fderiv ℝ (fun u ↦ upsilon σ χ (regroup m (z.1, u))) z.2 w =
      concatenate (w 1 • deriv (fun v ↦ σ (z.1, v)) (z.2 1))
        (Barrier.scalarIsometry (fderiv ℝ g z.2 w)) :=
    DFunLike.congr_fun ((unpack k 1).symm.toContinuousLinearMap.hasFDerivAt.comp z.2
      (hF.prodMk hG)).fderiv w
  have ha : ‖fderiv ℝ g z.2 w‖ ≤ ‖w‖ * 1 + ‖w‖ * (1 + 2 * (k : ℝ)) := by
    unfold g
    rw [plane_derivative (z := z) hd w]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul (PiLp.norm_apply_le w 0) (hr.trans hγ.2.le) (norm_nonneg _) (norm_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul (PiLp.norm_apply_le w 1)
        (hv.trans (mul_le_of_le_one_right (by positivity) hγ.2.le)) (norm_nonneg _) (norm_nonneg _)
  rw [he]
  refine (DiskMetric.cat_bound _ _).trans ?_
  rw [norm_smul,Barrier.scalarIsometry.norm_map]
  exact (add_le_add (mul_le_mul (PiLp.norm_apply_le w 1) hb (norm_nonneg _) (norm_nonneg _))
    ha).trans_eq (by ring)

#print axioms transverse

end DefinableGradient.Return.Central
