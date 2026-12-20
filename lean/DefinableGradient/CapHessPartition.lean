module

public import DefinableGradient.CapHessFibers

/-! # Cylindrical refinement of the ordered finite fibers -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Cap.Boundary
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp Levels.BandCells Cover ScalarCounts
variable {S : OMinimal} {n : ℕ+} {O : Set (Point n)} {E : Point n → Set ℝ}
local notation "m" => n.val

/-- Lemma 5.16 (lem:cap-hessian, eq:cap-finite-fibers).
Decompose by fiber cardinality and apply the simultaneous cylindrical
C² refinement to the ordered sections, including the empty list. -/
theorem partition (ho : S.DefSet O) (he : ScalarFamily S E) (hf : ∀ y, (E y).Finite) :
    ∃ F : Set (Set (Point n)), F.Finite ∧ IsPartition O F ∧
      ∀ W ∈ F, S.DefSet W ∧ ∃ (q : ℕ) (f : Fin q → Point n → ℝ),
        (∀ i, S.DefScalar univ (f i)) ∧ (∀ i, ContDiffOn ℝ 2 (f i) W) ∧
        ∀ x ∈ W, StrictMono (fun i ↦ f i x) ∧ range (fun i ↦ f i x) = E x := by
  obtain ⟨N,hN⟩ := Levels.WorkPrimitive.finite_uniform S m E he hf
  let count := fun y ↦ (⟨(E y).ncard,Nat.lt_succ_of_le (hN y)⟩ : Fin (N+1))
  obtain ⟨F,hF,hp,h⟩ := finite_parts O count
  apply refine_parts hF hp
  intro V hv
  obtain ⟨j,hj⟩ := h V hv
  obtain ⟨hc,g,hg,hs⟩ := cardinality_sections n.pos he hf j.val
  have hd : S.DefSet V := by
    rw [hj]
    exact iff_test ((show Test S (fun y ↦ y ∈ O) from ho).conj
      (show Test S (fun y ↦ (E y).ncard = j.val) from hc))
      (fun _ ↦ and_congr_right fun _ ↦ ⟨fun e ↦ Fin.ext e,fun e ↦ congrArg Fin.val e⟩)
  have hm (i) : S.DefMap V (singletonCoord ∘ g i) :=
    S.defMap_subset n.pos one_pos (hg i) hd (subset_univ _)
  obtain ⟨G,hG,hpG,h'⟩ := trace_partition one_pos hd hm
  refine ⟨G,hG,hpG,fun W hw ↦ ⟨(h' _ hw).1,j.val,g,hg,?_,?_⟩⟩
  · intro i
    exact (EuclideanSpace.proj (0 : Fin 1) : Point 1 →L[ℝ] ℝ).contDiff.comp_contDiffOn
      ((h' _ hw).2.2 i)
  · intro x hx
    have hv' := (hpG.1 W hw).1 hx
    rw [hj] at hv'
    exact hs x (congrArg Fin.val hv'.2)

/-- Lemma 5.16 (lem:cap-hessian, eq:cap-chosen-sections).
Collect the scalar sections into a single definable C² map.
For q = 0 the graph is still defined on the stated domain. -/
theorem collect_sections {q : ℕ} {f : Fin q → Point n → ℝ}
    (ho : S.DefSet O) (hf : ∀ i, S.DefScalar univ (f i))
    (hc : ∀ i, ContDiffOn ℝ 2 (f i) O) :
    S.DefMap O (fun y ↦ (toLp 2 (fun i ↦ f i y) : Point q)) ∧
    ContDiffOn ℝ 2 (fun y ↦ (toLp 2 (fun i ↦ f i y) : Point q)) O := by
  refine ⟨?_,contDiffOn_euclidean.mpr hc⟩
  apply map_of_test
  have hk := Nat.add_pos_left n.pos q
  apply iff_test (((first m q).mem hk n.pos ho).conj
    (Test.all _ (fun i ↦ scalar (hf i) hk n.pos (first m q) (second m q i))))
  intro z
  apply and_congr_right
  intro _
  exact ⟨fun h ↦ PiLp.ext fun i ↦ (h i).2,
    fun h i ↦ ⟨mem_univ _,congrArg (fun t : Point q ↦ t i) h⟩⟩

#print axioms partition
#print axioms collect_sections

end DefinableGradient.Cap.Boundary
