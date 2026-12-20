module

public import DefinableGradient.VerticalLiftTest

/-! # The cut functions over the selected open cell -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.Vertical
open Matrix OMinimal Formula Minimum NormalChart Time ScalarCounts

variable (C : Width) {p e : Point C.k} {H : ℝ} {E : Set (Point (C.m + 1))}
  {Y : Point C.m → ℝ → Point (C.m + 1)}

/-- Lemma 3.33 (lem:s3-lift, eq:s3-cuts), the first and last entries
of the ordered sections list are exactly zero and one. -/
theorem ends {F : Set ℝ} {l : ℕ} {u : Fin (l + 1) → ℝ}
    (h0 : F ⊆ Icc 0 1) (h1 : 1 ∈ F) (ho : StrictMono u)
    (hr : range u = insert 0 (frontier F)) :
    u 0 = 0 ∧ u (Fin.last l) = 1 ∧ ∀ i, u i ∈ Icc 0 1 := by
  have hb (i) : u i ∈ Icc 0 1 := by
    have h := mem_range_self i (f := u)
    rw [hr] at h
    rcases h with h | h
    · rw [h]
      exact left_mem_Icc.mpr zero_le_one
    · exact closure_minimal h0 isClosed_Icc (frontier_subset_closure h)
  have ht : (1 : ℝ) ∈ frontier F := by
    refine ⟨subset_closure h1,?_⟩
    intro h
    have hi := interior_mono h0 h
    rw [interior_Icc] at hi
    exact lt_irrefl _ hi.2
  obtain ⟨i,hi⟩ := (show (0 : ℝ) ∈ range u by rw [hr]; exact mem_insert _ _)
  obtain ⟨j,hj⟩ := (show (1 : ℝ) ∈ range u by rw [hr]; exact mem_insert_of_mem _ ht)
  exact ⟨le_antisymm ((ho.monotone (Fin.zero_le i)).trans_eq hi) (hb _).1,
    le_antisymm (hb _).2 (hj.symm.trans_le (ho.monotone (Fin.le_last j))),hb⟩

/-- Lemma 3.33 (lem:s3-lift, eq:s3-cuts), select the compatible
cylindrical decomposition over a single open base cell. The original
test is constant on every intervening interval. -/
theorem cuts (hd : C.S.DefSet E) (hY : ∀ b ∈ C.U, ∀ s, Y b s = concatenate b
      (singletonCoord (⟪e, C.h b⟫ + C.a b * (⟪e, p⟫ + s)))) :
    ∃ O ∈ C.family, IsOpen O ∧ ∃ (l : ℕ) (α : Fin (l + 1) → Point C.m → ℝ)
      (τ : Fin l → Bool), (∀ i, C.S.DefScalar O (α i) ∧ ContDiffOn ℝ 1 (α i) O) ∧
      ∀ y ∈ O, α 0 y = 0 ∧ α (Fin.last l) y = 1 ∧
        (∀ i, α i y ∈ Icc 0 1) ∧ StrictMono (fun i ↦ α i y) ∧
          ∀ i : Fin l, ∀ s ∈ Ioo (α i.castSucc y) (α i.succ y), (Y y s ∈ E ↔ τ i = true) := by
  classical
  obtain ⟨A,hA,hh⟩ := test C hd hY
  have hB := complete C
  obtain ⟨U,⟨l,hl⟩,α,_,hdU,hU,hα,hc,he⟩ := ordered_sections C.positiveDim C.time hB hA
  cases l with
  | zero => exact absurd hl (lt_irrefl _)
  | succ l =>
    obtain ⟨V,hVU,hoV,hdV,hV,hst⟩ := compatible_stack C.time hB hA hdU hU
      (fun i ↦ scalar_on_base (hα i) hdU) (fun x hx ↦ (he x hx).1) (by
        intro x hx v hv
        change v ∈ range (fun i ↦ α i x)
        rw [(he x hx).2]
        exact mem_insert_of_mem 0 hv)
    have hlate : C.J ∩ C.B ⁻¹' (V ∩ C.U) ∈ C.𝓓 := by
      refine C.time.upward (C.time.inter hV C.visits.1) ?_ inter_subset_left
      exact fun t ht ↦ ⟨ht.1.1,ht.1.2,(C.tube.1 (C.coords t ht.2).1).1⟩
    obtain ⟨O,hO,hdo,ho,_,_,hlate'⟩ := late_base_cell C.time hB
      (Test.conj hdV C.base.2) (hoV.inter C.base.1) hlate
    have hOV := hO.trans inter_subset_left
    have hm : O ∈ C.family := ⟨hO.trans inter_subset_right,hdo,
      C.time.upward (C.time.inter C.visits.1 hlate') (fun _ h ↦ ⟨h.1,h.2.2⟩)
        (fun _ h ↦ C.time.domain C.visits.1 h.1)⟩
    let τ := fun i : Fin l ↦ decide (stackBand V α i.succ.castSucc ⊆ A)
    refine ⟨O,hm,ho,l,α,τ,fun i ↦ ⟨scalar_on_base (hα i) hdo,
      (hc i).mono (hOV.trans hVU)⟩,?_⟩
    intro y hy
    obtain ⟨hord,hr⟩ := he y (hVU (hOV hy))
    have hs (s) := hh y (hm.1 hy) s
    have hsub : {s : ℝ | concatenate y (singletonCoord s) ∈ A} ⊆ Icc 0 1 := by
      intro s hv
      rcases (hs s).mp hv with rfl | h
      · exact right_mem_Icc.mpr zero_le_one
      · exact Ioo_subset_Icc_self h.1
    obtain ⟨h0,h1,hb⟩ := ends (l := l) hsub ((hs 1).mpr (.inl rfl)) hord hr
    refine ⟨h0,h1,hb,hord,?_⟩
    intro i s hv
    have hu : s ∈ Ioo (0 : ℝ) 1 :=
      ⟨(hb i.castSucc).1.trans_lt hv.1,hv.2.trans_le (hb i.succ).2⟩
    have hmem : concatenate y (singletonCoord s) ∈ stackBand V α i.succ.castSucc := by
      refine ⟨y,hOV hy,s,⟨?_,?_⟩,rfl⟩
      · intro j hj
        rw [show j = i.castSucc from Fin.ext (Nat.succ.inj hj)]
        exact hv.1
      · intro j hj
        rw [show j = i.succ from Fin.ext hj]
        exact hv.2
    simp only [τ,decide_eq_true_eq]
    constructor
    · intro h
      exact (hst.2 i.succ.castSucc).resolve_right fun hn ↦
        disjoint_left.mp hn hmem ((hs s).mpr (.inr ⟨hu,h⟩))
    · intro h
      exact (Or.resolve_left ((hs s).mp (h hmem)) hu.2.ne).2

#print axioms ends
#print axioms cuts

end DefinableGradient.Visits.Vertical
