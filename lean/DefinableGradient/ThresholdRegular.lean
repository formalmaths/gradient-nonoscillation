module

public import DefinableGradient.ThresholdDeep

/-! # Smoothness and strict decrease at threshold zeros -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.Threshold
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits FrameWeighted

variable (C : Data) {a : Point C.m → ℝ} {W : Set (Point C.m)}
    {O : Set (Point (C.m + 1))} {f : Point (C.m + 1) → ℝ}
    {D G : Set ℝ} {Δ : ℝ → ℝ}

/-- Lemma 4.5 (nri:glorder:transfer, eq:threshold-decrease).
Restrict to nonzero normals before taking the norm. Compose the
chart, the polar observation and the energy on their open domains. -/
theorem regular (ho : IsOpen O) (hf : ContDiffOn ℝ 1 f O)
    (hΔ : ∀ t ∈ C.positiveTimes ∩ C.Q ⁻¹' O, Δ t = C.energy t - f (C.Q t)) :
    IsOpen (C.positiveTimes ∩ C.Q ⁻¹' O) ∧ ContDiffOn ℝ 1 Δ (C.positiveTimes ∩ C.Q ⁻¹' O) := by
  obtain ⟨hj,hc⟩ := Barrier.NoReturn.visits_data C.toNormal
  have hp : IsOpen C.positiveTimes := C.radii.2.1.isOpen_inter_preimage hj isOpen_Ioi
  have hs : C.positiveTimes ⊆ C.𝓙 := inter_subset_left
  have hn : ∀ t ∈ C.positiveTimes, C.n t ≠ 0 := by
    intro t ht
    exact norm_pos_iff.mp ((show 0 < C.ρ t from ht.2).trans_eq (C.radii.2.2 _ ht.1).2)
  have hr : ContDiffOn ℝ 1 C.ρ C.positiveTimes :=
    ((hc.snd.mono hs).norm ℝ hn).congr (fun _ ht ↦ (C.radii.2.2 _ ht.1).2)
  have hb : ContDiffOn ℝ 1 C.B C.positiveTimes := hc.fst.mono hs
  have hQ : ContDiffOn ℝ 1 C.Q C.positiveTimes := by
    apply contDiffOn_euclidean.mpr
    intro i
    cases i using Fin.addCases with
    | left i =>
      exact (contDiffOn_euclidean.mp hb i).congr (fun _ _ ↦ Fin.append_left _ _ i)
    | right i => exact hr.congr (fun _ _ ↦ Fin.append_right _ _ i)
  have he : ContDiffOn ℝ 1 C.energy C.J := C.flow.regular.comp C.flow.path C.flow.range
  exact ⟨hQ.continuousOn.isOpen_inter_preimage hp ho,
    ((he.mono (inter_subset_left.trans (hs.trans (C.time.domain C.visits.1)))).sub
      (hf.comp (hQ.mono inter_subset_left) (fun _ ht ↦ ht.2))).congr (fun t ht ↦ hΔ t ht)⟩

variable {A : Set ℝ}

/-- Lemma 4.5 (nri:glorder:transfer, eq:threshold-decrease).
Continuity of the derivative at a zero and the mean value theorem
give a whole interval of strict decrease. -/
theorem decrease (ho : IsOpen A) (hc : ContDiffOn ℝ 1 Δ A) (hs : D ⊆ A)
    (hd : ∀ t ∈ D, Δ t = 0 → deriv Δ t < 0) (v) (hv : v ∈ D) (hz : Δ v = 0) :
    ∃ ε : ℝ, 0 < ε ∧ Ioo (v-ε) (v+ε) ⊆ A ∧ StrictAntiOn Δ (Ioo (v-ε) (v+ε)) := by
  have h := (hc.continuousOn_deriv_of_isOpen ho le_rfl).isOpen_inter_preimage ho
    (isOpen_Iio (a := (0 : ℝ)))
  obtain ⟨ε,hε,hi⟩ := Metric.isOpen_iff.mp h v ⟨hs hv,hd _ hv hz⟩
  rw [Real.ball_eq_Ioo] at hi
  have hsub := hi.trans inter_subset_left
  refine ⟨ε,hε,hsub,strictAntiOn_of_deriv_neg (convex_Ioo _ _) (hc.continuousOn.mono hsub) ?_⟩
  exact fun _ ht ↦ (hi (interior_subset ht)).2

#print axioms regular
#print axioms decrease

end DefinableGradient.Excursions.Threshold
