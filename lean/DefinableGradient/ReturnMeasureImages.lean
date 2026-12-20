module

public import DefinableGradient.ReturnMeasurePieces

/-! # Sum of the lengths of the injective images -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace DefinableGradient.Return.Central

variable {f : ℝ → ℝ} {V T : Set ℝ} {n : ℕ} {A : ℕ → Set ℝ}

/-- Lemma 6.3 (nri:centralmeasure, eq:return-multiplicities). The number
of images containing a fixed value cannot exceed the fiber cardinality,
because their preimages lie on disjoint pieces. -/
theorem count_images (hd : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (ha : ∀ i, A i ⊆ V) (s : ℝ) (hc : {x ∈ V | f x = s}.encard ≤ n) (L : Finset ℕ) :
    ∑ i ∈ L, (f '' A i).indicator (1 : ℝ → ℝ≥0∞) s ≤ n := by
  classical
  let P := L.filter fun i ↦ s ∈ f '' A i
  have hh (i) (hi : i ∈ P) : ∃ x ∈ A i, f x = s := (Finset.mem_filter.mp hi).2
  choose! x hx he using hh
  have hi : InjOn x P := by
    intro i hi j hj h
    by_contra hn
    exact Set.disjoint_left.mp (hd hn) (hx i hi) (h.symm ▸ hx j hj)
  have hm : MapsTo x P {t ∈ V | f t = s} := fun i hi ↦ ⟨ha i (hx i hi),he i hi⟩
  have h := (Set.encard_le_encard_of_injOn hm hi).trans hc
  rw [encard_coe_eq_coe_finsetCard] at h
  simp only [indicator_apply,Pi.one_apply,Finset.sum_boole]
  change (P.card : ℝ≥0∞) ≤ n
  exact_mod_cast h

/-- Lemma 6.3 (nri:centralmeasure, eq:return-multiplicities). Integrate
the image count and take the supremum over finite sums. -/
theorem image_mass (hd : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (ha : ∀ i, A i ⊆ V) (hm : ∀ i, MeasurableSet (f '' A i))
    (hr : MapsTo f V T) (hc : ∀ s ∈ T, {x ∈ V | f x = s}.encard ≤ n) :
    ∑' i, volume (f '' A i) ≤ n * volume T := by
  refine CompleteLattice.summable.tsum_le_of_sum_le fun L ↦ ?_
  let F := fun i ↦ (f '' A i).indicator (1 : ℝ → ℝ≥0∞)
  have hF (i) : Measurable (F i) := measurable_const.indicator (hm i)
  have he (i) : volume (f '' A i) = ∫⁻ s in T, F i s := by
    have hs : f '' A i ⊆ T := image_subset_iff.mpr (hr.mono_left (ha i))
    unfold F
    rw [setLIntegral_indicator (hm i),inter_eq_self_of_subset_left hs]
    simp
  simp_rw [he]
  rw [← lintegral_finsetSum L (fun i _ ↦ hF i),← setLIntegral_const]
  exact setLIntegral_mono measurable_const fun s hs ↦ count_images hd ha s (hc s hs) L

#print axioms count_images
#print axioms image_mass

end DefinableGradient.Return.Central
