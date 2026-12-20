module

public import DefinableGradient.EnergyBandsCoordinate

/-! # The exact vertical derivative of the increasing energy coordinate -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.EnergyBands
open Matrix OMinimal Formula Minimum NormalChart BandCells

variable {m : ℕ} {V : Set (Point m)} {a c L : Point m → ℝ}
  {B : Set (Point m × ℝ)} {g e : Point m × ℝ → ℝ}

/-- Lemma 3.25 (lem:bands, eq:band-coordinate). Differentiate at
fixed y and solve the vertical identity for the derivative of e. -/
theorem coordinate_derivative (ho : IsOpen B) (hg : ContDiffOn ℝ 2 g B)
    (he : ContDiffOn ℝ 2 e (V ×ˢ Ioo (0 : ℝ) 1))
    (hm : ∀ z ∈ V ×ˢ Ioo (0 : ℝ) 1, (z.1, e z) ∈ B)
    (heq : ∀ z ∈ V ×ˢ Ioo (0 : ℝ) 1, g (z.1, e z) = z.2 * L z.1)
    {y : Point m} (hy : y ∈ V) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (hl : 0 < L y)
    (hp : 0 < deriv (fun t ↦ g (y, t)) (e (y, v))) :
    deriv (fun t ↦ e (y, t)) v = (deriv (fun t ↦ g (y, t)) (e (y, v)))⁻¹ * L y ∧
    0 < deriv (fun t ↦ e (y, t)) v := by
  have hc : ContDiffOn ℝ 2 (fun t ↦ e (y,t)) (Ioo (0 : ℝ) 1) :=
    he.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ ht ↦ ⟨hy,ht⟩)
  have hv' := (hc.contDiffAt (isOpen_Ioo.mem_nhds hv)).differentiableAt (by norm_num)
  have hd : DifferentiableAt ℝ (fun t ↦ g (y,t)) (e (y,v)) :=
    ((hg.contDiffAt (ho.mem_nhds (hm (y,v) ⟨hy,hv⟩))).differentiableAt (by norm_num)).comp _
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have h := hd.hasDerivAt.comp v hv'.hasDerivAt
  have hr : (fun t ↦ t * L y) =ᶠ[𝓝 v] (fun t ↦ g (y,t)) ∘ (fun t ↦ e (y,t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hv] with t ht using (heq (y,t) ⟨hy,ht⟩).symm
  have hs := (h.congr_of_eventuallyEq hr).unique ((hasDerivAt_id' v).mul_const (L y))
  rw [one_mul] at hs
  have he' : deriv (fun t ↦ e (y,t)) v =
      (deriv (fun t ↦ g (y,t)) (e (y,v)))⁻¹ * L y := by
    rw [← hs,inv_mul_cancel_left₀ hp.ne']
  exact ⟨he',he'.symm ▸ mul_pos (inv_pos.mpr hp) hl⟩

#print axioms coordinate_derivative

end DefinableGradient.Levels.EnergyBands
