module

public import DefinableGradient.DiskMetricOriginal

/-! # The two metrics in the field estimates -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskRows
open Matrix OMinimal Formula Minimum DiskMetric

variable (C : Anchored)

/-- Lemma 3.17 (lem:disk-rows), the inclusion i(c,s) = (c,se). -/
def includeAxis : Point C.m × ℝ →L[ℝ] Point C.m × Point C.k :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (x.1,x.2 • C.e)
      map_add' := by intro x y; exact Prod.ext rfl (add_smul _ _ _)
      map_smul' := by intro r x; exact Prod.ext rfl (smul_smul r x.2 C.e).symm }

/-- Lemma 3.17 (lem:disk-rows), the supremum over W as specified. -/
def tau : ℝ := max 1 (sSup ((fun y ↦ ‖(C.G y)⁻¹‖) '' C.W))

/-- Lemma 3.17 (lem:disk-rows), the bound used in both field estimates. -/
theorem tau_bound : 1 ≤ tau C ∧ ∀ y ∈ C.W, ‖(C.G y)⁻¹‖ ≤ tau C := by
  obtain ⟨M,hM⟩ := C.bounded
  have hb : BddAbove ((fun y ↦ ‖(C.G y)⁻¹‖) '' C.W) := by
    refine ⟨M,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hM ⟨y,hy,rfl⟩)
  exact ⟨le_max_left _ _,fun y hy ↦
    (le_csSup hb (mem_image_of_mem _ hy)).trans (le_max_right _ _)⟩

/-- Lemma 3.17 (lem:disk-rows), the set ℬ, including the physical
pullback exactly on the admissible locus. -/
def metrics (y : Point C.m) (z : Point C.k) : Set (Mat (C.m + C.k.val)) :=
  {B C y z} ∪ (fun x ↦ physical C x.1 x.2) '' {x ∈ C.𝓞 | x = (y,z)}

/-- Lemma 3.17 (lem:disk-rows, eq:disk:both), apply Lemma 3.16
once for all matrices in the specified set. -/
theorem both :
    ∃ l : ℕ+, ∃ α : ℝ, 1 ≤ α ∧ ∃ E ∈ C.family, IsOpen E ∧ ∃ j : Point C.m → Point l,
      Bornology.IsBounded (j '' E) ∧ C.S.DefMap E j ∧ ContDiffOn ℝ 2 j E ∧ E ⊆ C.W ∧
      ∀ σ ∈ Ioo (0 : ℝ) 1, ∃ O ∈ C.family, O ⊆ E ∧ ∀ y ∈ O, ∀ z ∈ C.D,
      ∀ c : Point C.m, ∀ Z : Point C.k, ∀ Υ ∈ metrics C y z,
      ‖toEuclideanLin (scale C y * (Υ - baseline C y)) (concatenate c Z)‖ ≤
        α * ‖fderiv ℝ j y c‖ + σ * ‖Z‖ := by
  obtain ⟨l,α,hα,E,hE,ho,j,hb,hd,hc,hs,h⟩ := disk_metric_original C
  refine ⟨l,α,hα,E,hE,ho,j,hb,hd,hc,hs,?_⟩
  intro σ hσ
  obtain ⟨O,hO,ho',he⟩ := h σ hσ
  refine ⟨O,hO,ho',?_⟩
  rintro y hy z hz c Z Υ (hΥ | ⟨x,⟨hx,rfl⟩,rfl⟩)
  · rw [mem_singleton_iff.mp hΥ]
    exact (he y hy c Z).1 z hz
  · exact (he y hy c Z).2 z hz hx

#print axioms includeAxis
#print axioms tau
#print axioms tau_bound
#print axioms metrics
#print axioms both

end DefinableGradient.NormalChart.DiskRows
