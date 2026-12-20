module

public import DefinableGradient.WidthCellsOriginal
public import DefinableGradient.Excursions
public import DefinableGradient.Access
public import DefinableGradient.VisitBoundary

/-! # The smooth open base for an accessed width -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.WidthVisits
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits

variable (C : Data) {a : Point C.m → ℝ} {W O : Set (Point C.m)}
    {K : ℝ} {u : ℝ → Point C.k}

/-- Lemma 4.2 (lem:exterior-visits). Accessed widths satisfy 3.2
with the actual base map and radial coordinate. -/
theorem access (ha : a ∈ C.accessed) :
    1 ≤ C.m ∧ HasLimit C.𝓓 C.𝓙 (a ∘ C.B) 0 ∧ Clearance C.S C.𝓓 C.𝓙 C.B (a ∘ C.B) := by
  have hρ (t) (h : t ∈ C.𝓙) := (C.radii.2.2 _ h).2
  apply accessed_width C.S C.m C.J C.𝓓 C.time C.𝓙 C.visits.1 C.U C.base.2 C.B
    (fun _ h ↦ (C.tube.1 (C.coords _ h).1).1) C.complete C.ρ
    (fun t h ↦ (hρ t h).symm ▸ norm_nonneg _) _ _ a ha.1.1 ha.1.2 ha.2
  · intro V hv ε hε
    refine C.time.upward (C.clearance V hv ε hε) ?_ (fun _ h ↦ C.time.domain C.visits.1 h.1)
    exact fun t h ↦ ⟨h.1,by rw [hρ t h.1]; exact h.2⟩
  · intro ε hε
    refine C.time.upward (C.toNormal.normal_limit ε hε) ?_
      (fun _ h ↦ C.time.domain C.visits.1 h.1)
    rintro t ⟨ht,h⟩
    exact ⟨ht,by simpa [hρ t ht] using h⟩

/-- Lemma 4.2 (lem:exterior-visits, eq:exterior-smooth). In positive dimension zero belongs
to the complement, so the cap at one does not change the distance. -/
theorem collar (hm : 1 ≤ C.m) : Collar C.toNormal C.δ C.η := by
  refine ⟨?_,C.bounds.2,C.collar⟩
  intro y hy
  refine ⟨(C.distance y hy).1.1,?_⟩
  have h0 : (0 : Point C.m) ∈ C.Uᶜ := C.originAvoidance hm
  have hle : Metric.infDist y C.Uᶜ ≤ 1 :=
    (Metric.infDist_le_dist_of_mem h0).trans (Metric.mem_ball.mp (C.toNormal.base_unit hy)).le
  rw [(C.distance y hy).2]
  have hbd : BddBelow (insert 1 ((fun u ↦ ‖y - u‖) '' C.Uᶜ)) := by
    refine ⟨0,?_⟩
    rintro _ (rfl|⟨_,_,rfl⟩)
    · exact zero_le_one
    · exact norm_nonneg _
  apply le_antisymm
  · apply (Metric.le_infDist ⟨0,h0⟩).mpr
    intro z hz
    rw [dist_eq_norm]
    exact csInf_le hbd (Or.inr ⟨z,hz,rfl⟩)
  · apply le_csInf (insert_nonempty _ _)
    rintro _ (rfl|⟨z,hz,rfl⟩)
    · exact hle
    · dsimp only
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hz

/-- Lemma 4.2 (lem:exterior-visits, eq:exterior-smooth).
Use the chart bound for the weighted derivative of the frame,
and take the open restriction of 3.6. -/
theorem smooth (ha : a ∈ C.accessed) (hm : 1 ≤ C.m) :
    ∃ W ∈ C.baseFamily, IsOpen W ∧ ContDiffOn ℝ 3 a W ∧
      ∀ y ∈ W, ∀ v : Point C.k, ‖v‖ < C.η * Metric.infDist y Wᶜ →
        (y,v) ∈ C.T ∩ (W ×ˢ univ) := by
  have hN : ∀ y ∈ C.U, C.δ y * ‖fderiv ℝ C.N y‖ ≤ C.H := by
    intro y hy
    have h := C.chartBound y hy
    have h' := mul_nonneg (C.distance y hy).1.1.le (norm_nonneg (iteratedFDeriv ℝ 2 C.P y))
    linarith only [h,h',norm_nonneg (C.g y),norm_nonneg (C.g y)⁻¹,norm_nonneg (C.N y),
      norm_nonneg (fderiv ℝ C.P y)]
  obtain ⟨W,hs,ho,hd,hw,hc,hv⟩ := (width_restriction_original C.toNormal hm
    (C.originAvoidance hm) C.δ C.H C.η C.bounds.1 (collar C hm) hN a ha.1.1 ha.1.2).2
  exact ⟨W,⟨hs,hd,hw⟩,ho,hc,hv⟩

#print axioms access
#print axioms collar
#print axioms smooth

end DefinableGradient.Excursions.WidthVisits
