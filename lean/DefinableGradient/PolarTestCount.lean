module

public import DefinableGradient.PolarTestStack

/-! # Counting polar sections and excluding lower-dimensional tests -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.PolarTests
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits FrameWeighted

open ScalarCounts Levels.BandCells

variable {m q l : ℕ} {W : Set (Point m)} {E : Set (Point (m + 1))}
  {h : Fin q → Point m → ℝ} {x y : Point m} {s t : ℝ}

/-- Lemma 4.4 (lem:polar-type, eq:polar-cylinders). Indices of
the sections strictly below the point. -/
def lower (f : Fin l → Point m → ℝ) (x : Point m) (s : ℝ) : Finset (Fin l) :=
  Finset.univ.filter (fun i ↦ f i x < s)

/-- Lemma 4.4 (lem:polar-type, eq:polar-cylinders). Initial
segments of an ordered list are determined by their counts. -/
theorem same_lower {f : Fin l → Point m → ℝ}
    (hx : StrictMono (fun i ↦ f i x)) (hy : StrictMono (fun i ↦ f i y))
    (he : (lower f x s).card = (lower f y t).card) :
    lower f x s = lower f y t := by
  by_cases hl : lower f x s ⊆ lower f y t
  · exact Finset.eq_of_subset_of_card_le hl he.ge
  obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp hl
  apply Eq.symm
  refine Finset.eq_of_subset_of_card_le ?_ he.le
  intro j hj
  have hji : j ≤ i := le_of_not_gt fun h ↦ hi' (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(hy h).trans (Finset.mem_filter.mp hj).2⟩)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hx.monotone hji).trans_lt
    (Finset.mem_filter.mp hi).2⟩

/-- Lemma 4.4 (lem:polar-type, eq:polar-cylinders). An off-section
point of E belongs to an open strip. The same strip contains any
other point with the same strict comparisons. -/
theorem strip_at (hw : IsOpen W) (hc : ∀ i, ContinuousOn (h i) W)
    (ho : StrictMono (fun i ↦ h i x)) (ha : StackCompatible W h E)
    (hx : x ∈ W) (hs : ∀ i, s ≠ h i x)
    (hp : concatenate x (singletonCoord s) ∈ E) :
    ¬ dimension E < ((m + 1 : ℕ) : EReal) ∧
      ∀ y ∈ W, ∀ t : ℝ, (∀ i, t ≠ h i y) →
        (∀ i, h i x < s ↔ h i y < t) → concatenate y (singletonCoord t) ∈ E := by
  obtain ⟨k,hl,hr⟩ := (section_or_cut x s ho).resolve_left (by rintro ⟨i,hi⟩; exact hs i hi)
  have hx' : concatenate x (singletonCoord s) ∈ stackBand W h k :=
    ⟨x,hx,s,⟨fun i hi ↦ hl i (by omega),fun i hi ↦ hr i hi.ge⟩,rfl⟩
  have he := (ha.2 k).resolve_right fun hd ↦ disjoint_left.mp hd hx' hp
  constructor
  · intro hd
    have hmem := interior_maximal he (open_strip hw hc k) hx'
    rw [Boundary.small_interior _ hd] at hmem
    exact hmem
  intro y hy t ht hiff
  refine he ⟨y,hy,t,⟨fun i hi ↦ (hiff i).mp (hl i (by omega)),?_⟩,rfl⟩
  intro i hi
  exact lt_of_le_of_ne (le_of_not_gt fun h ↦ (hr i hi.ge).not_gt ((hiff i).mpr h)) (ht i)

#print axioms lower
#print axioms same_lower
#print axioms strip_at

end DefinableGradient.Excursions.PolarTests
