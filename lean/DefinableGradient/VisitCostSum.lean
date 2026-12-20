module

public import DefinableGradient.VisitCostPiece

/-! # The total speed integral over the given partition -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.Cost
open Matrix OMinimal Formula Minimum Time NormalChart Blocks ScalarCounts

variable {p : ℕ+} {τ s t : ℝ} {O Z : Set ℝ}
  {j : ℝ → Point p} {α : Point p} {l : ℕ+}
open intervalIntegral

/-- Lemma 3.37 (nri:debit, eq:s3-local-cost). Sum once over the
disjoint time pieces. This includes pieces consisting of a single time. -/
theorem total_cost (ho : IsOpen O) (hj : ContDiffOn ℝ 1 j O) (hi : Icc s t ⊆ O)
    (hτ : ∀ b ∈ Icc s t, ‖j b - α‖ ≤ τ) (hst : s ≤ t) (ht : 0 < τ)
    {P : Set (Set ℝ)} (hP : P ∈ Blocks.Part (Icc s t)) (hf : P.Finite) (hl : P.ncard ≤ l.val)
    (hs : ∀ Z ∈ P, Convex ℝ Z ∧
      ∀ i : Fin p, ∃ a : SignValue, ∀ b ∈ Z, Real.sign (deriv j b i) = a.val) :
    (∫ b in s..t, ‖deriv j b‖) ≤ 2 * p.val * l.val * τ := by
  have hu : (⋃ Z ∈ hf.toFinset, id Z) = Icc s t := by
    refine Subset.antisymm (iUnion₂_subset fun Z hZ ↦ (hP.1 _ (hf.mem_toFinset.mp hZ)).1) ?_
    intro b hb
    obtain ⟨Z,⟨hZ,hbZ⟩,_⟩ := hP.2 _ hb
    exact mem_biUnion (hf.mem_toFinset.mpr hZ) hbZ
  have hd : P.PairwiseDisjoint id := by
    intro X hX Y hY hne
    refine disjoint_left.mpr fun b hx hy ↦ hne ?_
    exact (hP.2 _ ((hP.1 _ hX).1 hx)).unique ⟨hX,hx⟩ ⟨hY,hy⟩
  have hm (Z) (hZ : Z ∈ hf.toFinset) : MeasurableSet (id Z) :=
    (hs _ (hf.mem_toFinset.mp hZ)).1.ordConnected.measurableSet
  have hj' : IntegrableOn (fun b ↦ ‖deriv j b‖) (Icc s t) :=
    ((hj.continuousOn_deriv_of_isOpen ho le_rfl).mono hi).norm.integrableOn_Icc
  rw [integral_of_le hst,← integral_Icc_eq_integral_Ioc,← hu,integral_biUnion_finset hf.toFinset hm
    (by rw [hf.coe_toFinset]; exact hd)
    (fun Z hZ ↦ hj'.mono_set (hP.1 _ (hf.mem_toFinset.mp hZ)).1)]
  calc
    _ ≤ ∑ _Z ∈ hf.toFinset, 2 * p.val * τ := by
      apply Finset.sum_le_sum
      intro Z h
      have hz := hf.mem_toFinset.mp h
      exact piece_cost ho hj hi hτ (hP.1 _ hz).1 (hP.1 _ hz).2 (hs _ hz).1 (hs _ hz).2
    _ = (P.ncard : ℝ) * (2 * p.val * τ) := by rw [ncard_eq_toFinset_card P hf]; simp
    _ ≤ l.val * (2 * p.val * τ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by positivity)
    _ = _ := by ring

#print axioms total_cost

end DefinableGradient.Visits.Cost
