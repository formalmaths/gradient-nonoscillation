module

public import DefinableGradient.DiskMetricSelection

/-! # Concatenating the blocks of the observation -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable {m a b : ℕ} {E : Set (Point m)} {S : OMinimal} {f : Point m → Point a}
    {g : Point m → Point b}

/-- Lemma 3.16 (lem:disk-metric, eq:disk:source), the bounded
definable C² blocks in j can be concatenated in order. -/
theorem concat_data (hm : 0 < m)
    (hf : Bornology.IsBounded (f '' E) ∧ S.DefMap E f ∧ ContDiffOn ℝ 2 f E)
    (hg : Bornology.IsBounded (g '' E) ∧ S.DefMap E g ∧ ContDiffOn ℝ 2 g E) :
    let j := fun y ↦ concatenate (f y) (g y)
    Bornology.IsBounded (j '' E) ∧ S.DefMap E j ∧ ContDiffOn ℝ 2 j E := by
  refine ⟨?_,?_,(unpack a b).symm.contDiff.comp_contDiffOn (hf.2.2.prodMk hg.2.2)⟩
  · obtain ⟨A,hA⟩ := hf.1.exists_norm_le
    obtain ⟨B,hB⟩ := hg.1.exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (A^2 + B^2),?_⟩
    rintro _ ⟨y,hy,rfl⟩
    rw [Real.le_sqrt (norm_nonneg _) (by positivity),Fourth.norm_cat]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hA _ (mem_image_of_mem f hy)) _)
      (pow_le_pow_left₀ (norm_nonneg _) (hB _ (mem_image_of_mem g hy)) _)
  · apply map_of_test
    have hn := Nat.add_pos_left hm (a+b)
    have hu : Tuple (fun x ↦ fstCoord a b (last m (a+b) x)) :=
      fun i ↦ second m (a+b) (i.castAdd b)
    have hv : Tuple (fun x ↦ last a b (last m (a+b) x)) :=
      fun i ↦ second m (a+b) (i.natAdd a)
    apply iff_test ((graph hf.2.1 hn hm (first _ _) hu).conj
      (graph hg.2.1 hn hm (first _ _) hv))
    intro x
    constructor
    · rintro ⟨⟨hx,hu'⟩,_,hv'⟩
      exact ⟨hx,(split_coords (n := a) (m := b) _).symm.trans (by rw [hu',hv'])⟩
    · rintro ⟨hx,he⟩
      rw [he,fstCoord_concat,last_concat]
      exact ⟨⟨hx,rfl⟩,hx,rfl⟩

/-- Lemma 3.16 (lem:disk-metric, eq:disk:source), each component of
the concatenated derivative is controlled with constant one. -/
theorem concat_derivative {y} (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y)
    (c : Point m) :
    let j := fun x ↦ concatenate (f x) (g x)
    ‖fderiv ℝ f y c‖ ≤ ‖fderiv ℝ j y c‖ ∧ ‖fderiv ℝ g y c‖ ≤ ‖fderiv ℝ j y c‖ := by
  have he : fderiv ℝ (fun x ↦ concatenate (f x) (g x)) y c =
      concatenate (fderiv ℝ f y c) (fderiv ℝ g y c) :=
    DFunLike.congr_fun ((unpack a b).symm.toContinuousLinearMap.hasFDerivAt.comp y
      (hf.hasFDerivAt.prodMk hg.hasFDerivAt)).fderiv c
  dsimp only
  rw [he]
  exact ⟨Fourth.norm_first _ _,chart_second_bound _ _⟩

#print axioms concat_data
#print axioms concat_derivative

end DefinableGradient.NormalChart.DiskMetric
