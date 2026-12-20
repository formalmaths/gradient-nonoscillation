module

public import DefinableGradient.GenericSmooth
public import DefinableGradient.WidthOrigin

/-! # Restriction to a smooth width, Lemma 3.6 -/

@[expose] public section
noncomputable section
open Set
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.NormalChart
open Time

/-- Lemma 3.6(ii) (lem:width-restriction), complete open type avoids
the relatively exceptional set of a dense open definable restriction. -/
theorem Normal.visits_good (C : Normal) {V : Set (Point C.m)} (hv : Generic.Good C.S C.U V) :
    C.𝓙 ∩ C.B ⁻¹' V ∈ C.𝓓 := by
  have hsmall := (C.complete _ (C.S.difference C.base.2 hv.defSet)).2 hv.exceptional
  refine C.time.upward (C.time.inter C.visits.1 hsmall) ?_
    (fun _ ht ↦ C.time.domain C.visits.1 ht.1)
  rintro t ⟨ht, _, hbad⟩
  have hu : C.B t ∈ C.U := (C.tube.1 (C.coords t ht).1).1
  exact ⟨ht, by_contra fun hn ↦ hbad ⟨ht, hu, hn⟩⟩

/-- Lemma 3.6(ii) (eq:width-collar), decreasing the open base can
only decrease the distance to its complement. -/
theorem Normal.restrict_collar (C : Normal) (h0 : 0 ∉ C.U)
    {δ : Point C.m → ℝ} {η : ℝ} (hc : Collar C δ η)
    {V : Set (Point C.m)} (hs : V ⊆ C.U) (y : Point C.m) (hy : y ∈ V)
    (v : Point C.k) (hv : ‖v‖ < η * Metric.infDist y Vᶜ) :
    (y, v) ∈ C.T ∩ (V ×ˢ univ) := by
  have hle : Metric.infDist y Vᶜ ≤ δ y := by
    rw [(hc.1 y (hs hy)).2]
    exact Metric.infDist_le_infDist_of_subset (compl_subset_compl.mpr hs) ⟨0, h0⟩
  exact ⟨hc.2.2 y (hs hy) v (hv.trans_le (mul_le_mul_of_nonneg_left hle hc.2.1.1.le)), hy,
    mem_univ _⟩

/-- Lemma 3.6 (lem:width-restriction), both assertions. The proof of
generic smoothness supplies the needed consequence of the cell decomposition
input at order three. All remaining steps use the normal chart hypotheses. -/
theorem width_restriction : WidthRestrictionStatement := by
  intro C hm h0 δ H η hH hc hN a _ ha
  refine ⟨width_origin C hm h0 δ H η hH hc hN, ?_⟩
  obtain ⟨V, hv, hd⟩ := Generic.scalar_smooth hm C.base.1 C.base.2 ha 3
  exact ⟨V, hv.sub, hv.op, hv.defSet, C.visits_good hv, by simpa using hd,
    C.restrict_collar h0 hc hv.sub⟩

#print axioms Normal.visits_good
#print axioms Normal.restrict_collar
#print axioms width_restriction

end DefinableGradient.NormalChart
