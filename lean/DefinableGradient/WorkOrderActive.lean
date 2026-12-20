module

public import DefinableGradient.WorkOrderNoUp

/-! # Regularity of a moving energy label along the trajectory -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Reserve) {V W : Set (Point C.m)} {r : ℕ} {M : ℝ}
    {e f v : Fin r → Point C.m × ℝ → ℝ} {d : Fin r → ℝ → ℝ}
variable {s t x : ℝ} {γ : ℝ → Point C.m × Point C.k}
variable {α β : Point C.m → ℝ} {u : Point C.m × ℝ → ℝ}

/-- Theorem 3.32 (nri:tilted:order, before eq:work-velocities).
The energy on the trajectory and the map into the full cylinder. -/
theorem path_energy (hs : W ⊆ V) (hγ : ProfileTrajectory C.DK C.Y C.Z W s t γ) :
    let b := fun x ↦ ((γ x).1, C.H (γ x))
    ContDiffOn ℝ 1 b (Icc s t) ∧ MapsTo b (Icc s t) (V ×ˢ univ) := by
  have hD : MapsTo γ (Icc s t) C.D := by
    intro x hx
    have hk := hγ.1 hx
    rw [C.restricted] at hk
    exact hk.1
  exact ⟨hγ.2.1.fst.prodMk (C.energy.1.comp hγ.2.1 hD),
    fun _ hx ↦ ⟨hs (hγ.2.2.1 hx).1,trivial⟩⟩

/-- Theorem 3.32 (nri:tilted:order, before eq:work-velocities).
Continuity of ξ on the closed interval and C¹ at all active
times, relative to that interval even at its endpoints. -/
theorem active_smooth (ho : IsOpen V) (hs : W ⊆ V)
    (hγ : ProfileTrajectory C.DK C.Y C.Z W s t γ)
    (ha : ContinuousOn α V) (hc : ContinuousOn β V)
    (hu : ContDiffOn ℝ 2 u (V ×ˢ Ioo 0 1))
    (hb : ∀ y ∈ V, StrictMonoOn (fun t ↦ u (y, t)) (Ioo 0 1) ∧
      BijOn (fun t ↦ u (y, t)) (Ioo 0 1) (Ioo (α y) (β y)))
    (hp : ∀ y ∈ V, ∀ t ∈ Ioo 0 1, 0 < deriv (fun v ↦ u (y, v)) t) :
    let ξ := fun x ↦ label α β u ((γ x).1, C.H (γ x))
    ContinuousOn ξ (Icc s t) ∧
      ∀ x ∈ Icc s t, ξ x ∈ Ioo 0 1 → ContDiffWithinAt ℝ 1 ξ (Icc s t) x := by
  obtain ⟨h,hb'⟩ := path_energy C hs hγ
  refine ⟨(label_continuous hu.continuousOn hb).comp h.continuousOn hb',?_⟩
  intro x hx hi
  obtain ⟨hB,hc'⟩ := label_regular ho ha hc hu hb hp
  have hy := (hb' hx).1
  have hz := (label_active (hb _ hy).2 (C.H (γ x))).2.1.mp hi
  exact ((hc'.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
    (hB.mem_nhds ⟨hy,hz⟩)).comp_contDiffWithinAt x (h x hx)

/-- Theorem 3.32 (nri:tilted:order, before eq:work-velocities).
The energy equals the active coordinate locally in time, so the
identity can be differentiated on the interior of the trajectory. -/
theorem active_local (hs : W ⊆ V) (hγ : ProfileTrajectory C.DK C.Y C.Z W s t γ)
    (hu : ContDiffOn ℝ 2 u (V ×ˢ Ioo 0 1))
    (hb : ∀ y ∈ V, StrictMonoOn (fun t ↦ u (y, t)) (Ioo 0 1) ∧
      BijOn (fun t ↦ u (y, t)) (Ioo 0 1) (Ioo (α y) (β y)))
    (hx : x ∈ Ioo s t)
    (hi : label α β u ((γ x).1, C.H (γ x)) ∈ Ioo 0 1) :
    let ξ := fun x ↦ label α β u ((γ x).1, C.H (γ x))
    ∀ᶠ z in 𝓝 x, C.H (γ z) = u ((γ z).1, ξ z) := by
  obtain ⟨h,hb'⟩ := path_energy C hs hγ
  have hξ := (label_continuous hu.continuousOn hb).comp h.continuousOn hb'
  have hnh := Icc_mem_nhds hx.1 hx.2
  filter_upwards [hnh,(hξ.continuousAt hnh) (isOpen_Ioo.mem_nhds hi)] with z hz hzi
  have hh := (label_active (hb _ (hb' hz).1).2 (C.H (γ z))).2
  exact (hh.2 (hh.1.mp hzi)).symm

#print axioms path_energy
#print axioms active_smooth
#print axioms active_local

end DefinableGradient.Levels.WorkOrder
