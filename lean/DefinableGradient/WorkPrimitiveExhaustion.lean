module

public import DefinableGradient.WorkPrimitiveFiber
public import DefinableGradient.ClusterLength

/-! # Exhausting a component by compact subintervals -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkPrimitive
open Matrix OMinimal Formula Minimum NormalChart

open intervalIntegral

/-- Lemma 3.29 (lem:work-primitive, eq:kernel-variation), monotone
convergence from closed subintervals of an arbitrary component. The
directed rational exhaustion used in Lemma 7.2 now starts at a. -/
theorem extend_open_bound {a b M : ℝ} (hM : 0 ≤ M) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioo a b)) (hn : ∀ u, 0 ≤ f u)
    (hi : ∀ s t, a < s → t < b → s ≤ t → (∫ u in s..t, f u) ≤ M) :
    IntegrableOn f (Ioo a b) ∧ (∫ u in Ioo a b, f u) ≤ M := by
  let Q := {q : ℚ // 0 < (q : ℝ)}
  let D := fun q : Q ↦ Ioc (a + (q.val : ℝ)) (b - q.val)
  have he : Ioo a b = ⋃ q, D q := by
    ext t
    constructor
    · intro ht
      obtain ⟨q, hq, hqt⟩ := exists_rat_btwn (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))
      obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hqt
      exact mem_iUnion.mpr ⟨⟨q, hq⟩, lt_sub_iff_add_lt'.mp h₁, by change t ≤ b - (q : ℝ); linarith⟩
    · intro ht
      obtain ⟨q, hq⟩ := mem_iUnion.mp ht
      exact ⟨(lt_add_of_pos_right a q.property).trans hq.1,
        hq.2.trans_lt (sub_lt_self _ q.property)⟩
  have hd : Directed (· ⊆ ·) D := by
    intro q r
    rcases le_total (q.val : ℝ) r.val with h | h
    · exact ⟨q, Subset.rfl, Ioc_subset_Ioc (add_le_add_right h a) (sub_le_sub_left h _)⟩
    · exact ⟨r, Ioc_subset_Ioc (add_le_add_right h a) (sub_le_sub_left h _), Subset.rfl⟩
  have hb : (∫⁻ u in Ioo a b, ENNReal.ofReal (f u)) ≤ ENNReal.ofReal M := by
    rw [he, setLIntegral_iUnion_of_directed _ hd]
    apply iSup_le
    intro q
    have ht := sub_lt_self b q.property
    rcases le_total (a + (q.val : ℝ)) (b - q.val) with h | h
    · have hi' : IntegrableOn f (D q) :=
        ((hc.mono (Icc_subset_Ioo (lt_add_of_pos_right _ q.property) ht)).integrableOn_Icc).mono_set
          Ioc_subset_Icc_self
      have hm := hi _ _ (lt_add_of_pos_right _ q.property) ht h
      rw [integral_of_le h] at hm
      rw [← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ hn)]
      exact ENNReal.ofReal_le_ofReal hm
    · simp [D, Ioc_eq_empty_of_le h]
  have hm := hc.aestronglyMeasurable (μ := volume) measurableSet_Ioo
  have hp : 0 ≤ᵐ[volume.restrict (Ioo a b)] f := ae_of_all _ hn
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hp).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hp hm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hM)

#print axioms extend_open_bound

end DefinableGradient.Levels.WorkPrimitive
