module

public import DefinableGradient.ReturnDiskGridUniform

/-! # Sample work limits, the total work limit and the lower level -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.DiskWork
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

variable (C : Comparison) {A X : Set (Point C.m)} {M : ℝ} {r : ℕ}
    {e v f : Fin r → Point C.m × ℝ → ℝ} {d : Fin r → ℝ → ℝ}
    {w : Point C.m × ℝ → ℝ}

/-- Lemma 6.5 (lem:return-work, after eq:return-truncate). On the
chosen label in band i, each earlier band has inverse label one and
each later band has inverse label zero. The limits add accordingly. -/
theorem sample_limit (ha : A ∈ C.T) (ho : IsOpen A)
    (hf : ∀ i, Density C.S A M (f i)) (hd : ∀ i, MapsTo (d i) (Icc 0 1) (Icc 0 M))
    (hu : ∀ i, Uniform C.T A (primitive (f i)) (d i))
    (hw : ∀ y ∈ A, ∀ E, w (y, E) = ∑ i, primitive (f i) y (v i (y, E)))
    (hv : ∀ i, MapsTo (v i) (A ×ˢ univ) (Icc 0 1))
    (ht : ∀ i, ∀ y ∈ A, ∀ E, {s ∈ Ioo 0 1 | e i (y, s) < E} = Ioo 0 (v i (y, E)))
    (hi : ∀ i, ∀ y ∈ A, ∀ t ∈ Ioo 0 1, v i (y, e i (y, t)) = t)
    (hr : ∀ y ∈ A, ∀ i j, i < j → ∀ t ∈ Ioo 0 1, ∀ t' ∈ Ioo 0 1, e i (y, t) < e j (y, t'))
    (i : Fin r) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    FamilyLimit (n := 0) C.T A (fun y ↦ w (y, e i (y, s))) (cumulative d i s) := by
  let t := fun j ↦ if j < i then (1 : ℝ) else if j = i then s else 0
  have ht' (j) : t j ∈ Icc 0 1 := by
    unfold t
    split_ifs
    · exact right_mem_Icc.mpr zero_le_one
    · exact Ioo_subset_Icc_self hs
    exact left_mem_Icc.mpr zero_le_one
  have hsum : (∑ j, d j (t j)) = cumulative d i s := by
    have h (j) : d j (t j) =
        (if j < i then d j 1 else 0) + (if j = i then d j s else 0) := by
      rcases lt_trichotomy j i with h|h|h
      · simp [t,h,h.ne]
      · subst j; simp [t]
      · simp [t,h.not_gt,h.ne', (primitive_error C ha (hf j) (hd j) (hu j)).2]
    simp only [h,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
      cumulative,Finset.sum_filter]
  have hval (y) (hy : y ∈ A) (j) : v j (y, e i (y, s)) = t j := by
    have h := clipped (e := fun a ↦ e j (y, a)) (v := fun E ↦ v j (y, E))
      (fun E ↦ hv j (show (y, E) ∈ _ from ⟨hy,trivial⟩)) (ht j y hy) (e i (y, s))
    rcases lt_trichotomy j i with h'|h'|h'
    · rw [show t j = 1 by simp [t,h']]
      exact h.1 (fun u hu ↦ hr y hy _ _ h' u hu s hs)
    · subst j; simpa [t] using hi i y hy s hs
    rw [show t j = 0 by simp [t,h'.not_gt,h'.ne']]
    exact h.2 (fun u hu ↦ (hr y hy _ _ h' s hs u hu).le)
  intro ε hε
  obtain ⟨V,hV,h⟩ := sum_limit C ha ho hf hd hu t ht' ε hε
  refine ⟨V,hV,?_⟩
  intro y hy hy'
  dsimp only
  rw [hw y hy,← hsum]
  simp only [hval y hy]
  exact h y hy hy'

/-- Lemma 6.5 (lem:return-work, after eq:return-truncate). The supremum
is the sum of the terminal primitives, attained above the bounded energy
range. The work vanishes below all bands. -/
theorem total_limit (ha : A ∈ C.T) (ho : IsOpen A)
    (hf : ∀ i, Density C.S A M (f i)) (hd : ∀ i, MapsTo (d i) (Icc 0 1) (Icc 0 M))
    (hu : ∀ i, Uniform C.T A (primitive (f i)) (d i))
    (hw : ∀ y ∈ A, ∀ E, w (y, E) = ∑ i, primitive (f i) y (v i (y, E)))
    (hv : ∀ i, MapsTo (v i) (A ×ˢ univ) (Icc 0 1))
    (ht : ∀ i, ∀ y ∈ A, ∀ E, {s ∈ Ioo 0 1 | e i (y, s) < E} = Ioo 0 (v i (y, E)))
    {b : ℝ} (hb : ∀ i, ∀ y ∈ A, ∀ s ∈ Ioo 0 1, b < e i (y, s) ∧ e i (y, s) < -b) :
    FamilyLimit (n := 0) C.T A (fun y ↦ ⨆ E, w (y, E)) (∑ i, d i 1) ∧
    ∀ y ∈ A, (∀ i, v i (y, b) = 0) ∧ w (y, b) = 0 ∧
      ∀ E, 0 ≤ w (y, E) ∧ w (y, E) ≤ ⨆ a, w (y, a) := by
  have hlabel (y) (hy : y ∈ A) (i) : v i (y, b) = 0 ∧ v i (y, -b) = 1 := by
    have h := clipped (e := fun a ↦ e i (y, a)) (v := fun E ↦ v i (y, E))
      (fun E ↦ hv i (show (y, E) ∈ _ from ⟨hy,trivial⟩)) (ht i y hy)
    exact ⟨(h b).2 (fun s hs ↦ (hb i y hy s hs).1.le),(h _).1
      (fun s hs ↦ (hb i y hy s hs).2)⟩
  have hmax (y) (hy : y ∈ A) (E) :
      0 ≤ w (y, E) ∧ w (y, E) ≤ ∑ i, primitive (f i) y 1 := by
    rw [hw y hy]
    have h (i) := primitive_range C (hf i) hy (hv i (show (y, E) ∈ _ from ⟨hy,trivial⟩))
    exact ⟨Finset.sum_nonneg fun i _ ↦ (h i).1.1,Finset.sum_le_sum fun i _ ↦ (h i).2⟩
  have hsup (y) (hy : y ∈ A) : (⨆ E, w (y, E)) = ∑ i, primitive (f i) y 1 := by
    apply ciSup_eq_of_forall_le_of_forall_lt_exists_gt
    · exact fun E ↦ (hmax y hy E).2
    intro a h
    refine ⟨-b,?_⟩
    rw [hw y hy]
    simpa only [fun i ↦ (hlabel y hy i).2] using h
  constructor
  · intro ε hε
    obtain ⟨V,hV,h⟩ := sum_limit C ha ho hf hd hu (fun _ ↦ 1)
      (fun _ ↦ right_mem_Icc.mpr zero_le_one) ε hε
    refine ⟨V,hV,?_⟩
    intro y hy hy'
    dsimp only
    rw [hsup y hy]
    exact h y hy hy'
  intro y hy
  refine ⟨fun i ↦ (hlabel y hy i).1,?_,?_⟩
  · rw [hw y hy]
    apply Finset.sum_eq_zero
    intro i _
    rw [(hlabel y hy i).1]
    exact intervalIntegral.integral_same
  intro E
  rw [hsup y hy]
  exact hmax y hy E

#print axioms sample_limit
#print axioms total_limit

end DefinableGradient.Return.DiskWork
