module

public import DefinableGradient.WorkOrderGrid

/-! # The energy difference along a trajectory and its first zero -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Reserve) {V W : Set (Point C.m)} {r : ℕ} {M : ℝ}
    {e f v : Fin r → Point C.m × ℝ → ℝ} {d : Fin r → ℝ → ℝ}
variable {s t x : ℝ} {γ : ℝ → Point C.m × Point C.k}

/-- Theorem 3.32 (nri:tilted:order, eq:work-velocities).
Membership in the actual restricted domain at all times. -/
theorem path_visits (hw : W ∈ C.T) (hγ : ProfileTrajectory C.DK C.Y C.Z W s t γ)
    (hx : x ∈ Icc s t) : γ x ∈ C.visits W := by
  rw [C.restriction _ (C.family.members _ hw).1]
  have hk := hγ.1 hx
  refine ⟨hk,(hγ.2.2.1 hx).1,?_⟩
  rw [C.restricted] at hk
  exact hk.2.2

/-- Theorem 3.32 (nri:tilted:order, eq:work-velocities).
Both components and the energy derivative at interior times. -/
theorem velocities (hγ : ProfileTrajectory C.DK C.Y C.Z W s t γ) (hx : x ∈ Ioo s t) :
    HasDerivAt (Prod.fst ∘ γ) (C.Y (γ x)) x ∧
    HasDerivAt (Prod.snd ∘ γ) (C.Z (γ x)) x ∧
    HasDerivAt (C.H ∘ γ) (fderiv ℝ C.H (γ x) (C.Y (γ x),C.Z (γ x))) x := by
  have h := hγ.2.2.2 x hx
  have hk := hγ.1 (Ioo_subset_Icc_self hx)
  rw [C.restricted] at hk
  exact ⟨(ContinuousLinearMap.fst ℝ (Point C.m) (Point C.k)).hasFDerivAt.comp_hasDerivAt x h,
    (ContinuousLinearMap.snd ℝ (Point C.m) (Point C.k)).hasFDerivAt.comp_hasDerivAt x h,
    ((C.energy.1.contDiffAt (C.domain.2.1.mem_nhds hk.1)).differentiableAt one_ne_zero).hasFDerivAt
      |>.comp_hasDerivAt x h⟩

/-- Theorem 3.32 (nri:tilted:order, eq:work-graph and
eq:work-grid-exclusion). The energy minus any fixed graph along
the path is C¹, with the indicated interior derivative. -/
theorem difference (ho : IsOpen V) (hs : W ⊆ V)
    (hγ : ProfileTrajectory C.DK C.Y C.Z W s t γ) {g : Point C.m → ℝ}
    (hg : ContDiffOn ℝ 2 g V) :
    let F := fun x ↦ C.H (γ x) - g (γ x).1
    ContDiffOn ℝ 1 F (Icc s t) ∧ ∀ x ∈ Ioo s t, HasDerivAt F
      (fderiv ℝ C.H (γ x) (C.Y (γ x),C.Z (γ x)) - fderiv ℝ g (γ x).1 (C.Y (γ x))) x := by
  have hD : MapsTo γ (Icc s t) C.D := by
    intro x hx
    have hk := hγ.1 hx
    rw [C.restricted] at hk
    exact hk.1
  have hy : MapsTo (Prod.fst ∘ γ) (Icc s t) V := fun _ h ↦ hs (hγ.2.2.1 h).1
  refine ⟨(C.energy.1.comp hγ.2.1 hD).sub
    ((hg.of_le (by norm_num)).comp hγ.2.1.fst hy),?_⟩
  intro x hx
  obtain ⟨hv,_,hH⟩ := velocities C hγ hx
  have hd := (hg.contDiffAt (ho.mem_nhds (hy (Ioo_subset_Icc_self hx)))).differentiableAt
    (by norm_num)
  exact hH.sub (hd.hasFDerivAt.comp_hasDerivAt x hv)

/-- Theorem 3.32 (nri:tilted:order, eq:work-grid-exclusion).
The first zero would have nonnegative derivative by the intermediate
value argument of Lemma 2.57, contradicting strict contact. -/
theorem exclude_crossing (hw : W ∈ C.T) (ho : IsOpen V) (hs : W ⊆ V)
    (hst : s < t) (hγ : ProfileTrajectory C.DK C.Y C.Z W s t γ)
    {u : Point C.m × ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (V ×ˢ Ioo 0 1))
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hneg : ∀ z ∈ C.visits W, C.H z = u (z.1, θ) → contact C.toComparison u z θ < 0)
    (hl : C.H (γ s) < u ((γ s).1, θ)) (hr : u ((γ t).1, θ) < C.H (γ t)) :
    False := by
  have hg : ContDiffOn ℝ 2 (fun y ↦ u (y, θ)) V :=
    hu.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hy ↦ ⟨hy,hθ⟩)
  obtain ⟨hc,hd⟩ := difference C ho hs hγ hg
  obtain ⟨x,hx,hz,hder⟩ := Time.first_upward_contact hc hst Subset.rfl
    (sub_neg.mpr hl) (sub_pos.mpr hr)
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2),(hd x hx).deriv] at hder
  exact (hneg _ (path_visits C hw hγ (Ioo_subset_Icc_self hx)) (sub_eq_zero.mp hz)).not_ge hder

#print axioms path_visits
#print axioms velocities
#print axioms difference
#print axioms exclude_crossing

end DefinableGradient.Levels.WorkOrder
