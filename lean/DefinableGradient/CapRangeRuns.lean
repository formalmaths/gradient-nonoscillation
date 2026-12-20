module

public import DefinableGradient.CapRangeCells

/-! # Maximal runs of consecutive included cells -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Components
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open ScalarCounts WithLp
variable {q l : ℕ} {R : Finset ℕ}

/-- Lemma 5.2 (lem:cap-components, eq:cap-runs). The set of starts
whose predecessor is not included. Its cardinality is l. -/
def starts (R : Finset ℕ) := R.filter (fun n ↦ n-1 ∉ R)

/-- Lemma 5.2 (lem:cap-components, eq:cap-runs). For each included
index find the first subsequent missing index. -/
theorem until_gap (hr : ∀ n ∈ R, 2 ≤ n ∧ n ≤ 2 * q) (a : ℕ) (ha : a ∈ R) :
    ∃ b, a ≤ b ∧ b ≤ 2 * q ∧ b+1 ∉ R ∧ ∀ n, a ≤ n → n ≤ b → n ∈ R := by
  have hex : ∃ n, a ≤ n ∧ n ∉ R :=
    ⟨2 * q+1,by have := hr a ha; omega,fun h ↦ by have := hr _ h; omega⟩
  let t := Nat.find hex
  have ht : a ≤ t ∧ t ∉ R := Nat.find_spec hex
  have hta : a < t := ht.1.lt_of_ne fun he ↦ ht.2 (he ▸ ha)
  have ht' : t ≤ 2 * q+1 := Nat.find_min' hex
    ⟨by have := hr a ha; omega,fun h ↦ by have := hr _ h; omega⟩
  refine ⟨t-1,by omega,by omega,by rw [Nat.sub_add_cancel (by omega)]; exact ht.2,?_⟩
  intro n hn hn'
  by_contra hh
  exact Nat.find_min hex (show n < t by omega) ⟨hn,hh⟩

/-- Lemma 5.2 (lem:cap-components, eq:cap-runs). The smallest left
endpoint of a contiguous included segment ending at n must be a start. -/
theorem previous_start (hr : ∀ n ∈ R, 2 ≤ n ∧ n ≤ 2 * q) (n : ℕ) (hn : n ∈ R) :
    ∃ a ∈ starts R, a ≤ n ∧ ∀ k, a ≤ k → k ≤ n → k ∈ R := by
  have hex : ∃ a, a ≤ n ∧ ∀ k, a ≤ k → k ≤ n → k ∈ R :=
    ⟨n,le_rfl,fun k h h' ↦ le_antisymm h h' ▸ hn⟩
  let a := Nat.find hex
  have ha : a ≤ n ∧ ∀ k, a ≤ k → k ≤ n → k ∈ R := Nat.find_spec hex
  have h := ha.2 a le_rfl ha.1
  have hp := hr a h
  refine ⟨a,Finset.mem_filter.mpr ⟨h,?_⟩,ha⟩
  intro hh
  apply Nat.find_min hex (show a-1 < a by omega)
  refine ⟨by omega,fun k hk hk' ↦ ?_⟩
  rcases eq_or_ne k (a-1) with rfl|he
  · exact hh
  exact ha.2 _ (by omega) hk'

/-- Lemma 5.2 (lem:cap-components, eq:cap-runs and eq:cap-run-order).
The increasing enumeration of all starts and the last included code in
each run, including the case of an empty R. -/
theorem runs (hr : ∀ n ∈ R, 2 ≤ n ∧ n ≤ 2 * q) :
    ∃ a b : Fin (starts R).card → ℕ,
      (∀ i, 2 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 2 * q) ∧
      (∀ i j, i < j → b i + 1 < a j) ∧
      ∀ n, n ∈ R ↔ ∃ i, a i ≤ n ∧ n ≤ b i := by
  let a := (starts R).orderEmbOfFin rfl
  have he : range a = (starts R : Set ℕ) := Finset.range_orderEmbOfFin _ _
  have hs (i) : a i ∈ starts R := by
    change a i ∈ (starts R : Set ℕ)
    rw [← he]
    exact mem_range_self _
  have ha (i) := Finset.mem_filter.mp (hs i)
  choose b hb using fun i ↦ until_gap hr (a i) (ha i).1
  refine ⟨a,b,fun i ↦ ⟨(hr _ (ha i).1).1,(hb i).1,(hb i).2.1⟩,?_,?_⟩
  · intro i j hij
    have h := a.strictMono hij
    by_contra! h'
    exact (ha j).2 ((hb i).2.2.2 _ (by omega) (by omega))
  · intro n
    constructor
    · intro hn
      obtain ⟨k,hk,hkn,h⟩ := previous_start hr n hn
      obtain ⟨i,rfl⟩ := show k ∈ range a from he.symm ▸ hk
      refine ⟨i,hkn,le_of_not_gt fun hn' ↦ ?_⟩
      exact (hb i).2.2.1 (h _ ((hb i).1.trans (Nat.le_succ _)) hn')
    · rintro ⟨i,hi,hj⟩
      exact (hb i).2.2.2 _ hi hj

#print axioms starts
#print axioms until_gap
#print axioms previous_start
#print axioms runs

end DefinableGradient.Bands.Components
