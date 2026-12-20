module

public import DefinableGradient.BandCellsCompatible

/-! # Eliminate the two exterior intervals by fiberwise boundedness -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart Cover

open ScalarCounts Blocks

variable {d q : ℕ} {V : Set (Point d)} {A : Set (Point (d + 1))}
  {h : Fin q → Point d → ℝ}

/-- Lemma 3.24 (lem:band-cells, eq:parameter-cylinders). No exterior
band of a nonempty base can lie in L. Use boundedness just at one
point of the base. This includes an empty list of sections. -/
theorem interior_cut (hv : V.Nonempty)
    (hb : ∀ x ∈ V, Bornology.IsBounded {t : ℝ | concatenate x (singletonCoord t) ∈ A})
    {k : Fin (q + 1)} (hk : stackBand V h k ⊆ A) : 0 < k.val ∧ k.val < q := by
  obtain ⟨x,hx⟩ := hv
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp (hb x hx)
  have hbound (t : ℝ) (ht : InBand h k x t) : -C ≤ t ∧ t ≤ C := by
    have h := hC t (hk ⟨x,hx,t,ht,rfl⟩)
    rwa [Real.norm_eq_abs,abs_le] at h
  obtain ⟨a,ha⟩ := (finite_range (fun i ↦ h i x)).bddBelow
  obtain ⟨b,hb⟩ := (finite_range (fun i ↦ h i x)).bddAbove
  constructor
  · by_contra! he
    obtain ⟨t,ht⟩ := exists_lt (min (-C) a)
    exact (lt_min_iff.mp ht).1.not_ge (hbound t ⟨fun i hi ↦ by omega,
      fun i _ ↦ (lt_min_iff.mp ht).2.trans_le (ha (mem_range_self i))⟩).1
  · by_contra! he
    obtain ⟨t,ht⟩ := exists_gt (max C b)
    exact (max_lt_iff.mp ht).1.not_ge (hbound t ⟨fun i _ ↦
      (hb (mem_range_self i)).trans_lt (max_lt_iff.mp ht).2,fun i hi ↦ by omega⟩).2

/-- Lemma 3.24 (lem:band-cells, eq:parameter-cylinders). Read the
adjacent endpoints of each selected band in the original order. -/
theorem adjacent_sections {r : ℕ} (e : Fin r ↪o Fin (q + 1))
    (he : ∀ i, 0 < (e i).val ∧ (e i).val < q) :
    ∃ a b : Fin r → Fin q, (∀ i, a i < b i) ∧ (∀ i j, i < j → b i ≤ a j) ∧
      ∀ i x v, InBand h (e i) x v ↔ v ∈ Ioo (h (a i) x) (h (b i) x) := by
  let a := fun i ↦ (⟨(e i).val - 1,by have := he i; omega⟩ : Fin q)
  let b := fun i ↦ (⟨(e i).val,(he i).2⟩ : Fin q)
  refine ⟨a,b,?_,?_,?_⟩
  · intro i
    have := he i
    change (e i).val - 1 < (e i).val
    omega
  · intro i j hij
    have : (e i).val < (e j).val := e.strictMono hij
    change (e i).val ≤ (e j).val - 1
    omega
  · intro i x v
    have := he i
    constructor
    · exact fun hv ↦ ⟨hv.1 (a i) (by dsimp [a]; omega),hv.2 (b i) rfl⟩
    · rintro ⟨hl,hr⟩
      constructor
      · intro j hj
        have : j = a i := Fin.ext (by dsimp [a]; omega)
        exact this.symm ▸ hl
      · intro j hj
        have : j = b i := Fin.ext hj
        exact this.symm ▸ hr

/-- Lemma 3.24 (lem:band-cells). Increasing enumeration of the selected
cells, with empty lists allowed. -/
theorem ordered_indices (J : Set (Fin q)) :
    ∃ (s : ℕ) (g : Fin s ↪o Fin q), range g = J := by
  classical
  let t := (Set.toFinite J).toFinset
  refine ⟨t.card,t.orderEmbOfFin rfl,?_⟩
  rw [Finset.range_orderEmbOfFin]
  exact (Set.toFinite J).coe_toFinset

#print axioms interior_cut
#print axioms adjacent_sections
#print axioms ordered_indices

end DefinableGradient.Levels.BandCells
