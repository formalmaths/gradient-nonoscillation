module

public import DefinableGradient.WorkOrderBlocks

/-! # Concatenating the observation blocks at order one -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Control
open Matrix OMinimal Formula Minimum NormalChart Time Blocks

section
variable {m a b : ℕ} {E : Set (Point m)} {S : OMinimal} {f : Point m → Point a}
    {g : Point m → Point b}

/-- Lemma 5.8 (lem:cap-controls, eq:cap-observations). The concatenation
of 3.16 at order one, as required for the sections. -/
theorem concat_data (hm : 0 < m)
    (hf : Bornology.IsBounded (f '' E) ∧ S.DefMap E f ∧ ContDiffOn ℝ 1 f E)
    (hg : Bornology.IsBounded (g '' E) ∧ S.DefMap E g ∧ ContDiffOn ℝ 1 g E) :
    let j := fun y ↦ concatenate (f y) (g y)
    Bornology.IsBounded (j '' E) ∧ S.DefMap E j ∧ ContDiffOn ℝ 1 j E := by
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


end

variable {m r : ℕ} {V : Set (Point m)} {S : OMinimal} {p : ℕ+} {f : Point m → Point p}

/-- Lemma 5.8 (lem:cap-controls, eq:cap-observations).
Scaling a block by a nonnegative real constant. -/
theorem scale_block (ho : IsOpen V) (hf : Bornology.IsBounded (f '' V) ∧
    S.DefMap V f ∧ ContDiffOn ℝ 1 f V) {a : ℝ} (ha : 0 ≤ a) :
    let g := fun x ↦ a • f x
    (Bornology.IsBounded (g '' V) ∧ S.DefMap V g ∧ ContDiffOn ℝ 1 g V) ∧
    ∀ y ∈ V, ∀ c, ‖fderiv ℝ g y c‖ = a * ‖fderiv ℝ f y c‖ := by
  intro g
  refine ⟨⟨?_,?_,(contDiffOn_const (c := a)).smul hf.2.2⟩,?_⟩
  · obtain ⟨B,hB⟩ := hf.1.exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨a * B,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    rw [show g y = a • f y from rfl,norm_smul,Real.norm_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (hB _ (mem_image_of_mem _ hy)) ha
  · have hd : S.DefMap univ (fun x : Point p ↦ a • x) := by
      apply map_of_test
      have hx : Tuple (fun z ↦ a • fstCoord p p z) :=
        fun i ↦ (Formula.const a).mul (first p p i)
      exact (Test.true_test S _).conj ((second p p).eq hx S)
    exact RankAux.compose_def p.pos hf.2.1 hd (fun _ _ ↦ mem_univ _)
  · intro y hy c
    have he := ((hf.2.2.contDiffAt (ho.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
    rw [show fderiv ℝ g y = _ from (he.const_smul a).fderiv]
    change ‖a • fderiv ℝ f y c‖ = _
    rw [norm_smul,Real.norm_of_nonneg ha]

/-- Lemma 5.8 (lem:cap-controls, eq:cap-observations).
Append the blocks in their index order. Both the dimension and the
squared derivative norm add, including for an empty list. -/
theorem append_blocks (hm : 0 < m) (ho : IsOpen V)
    (hf : Bornology.IsBounded (f '' V) ∧ S.DefMap V f ∧ ContDiffOn ℝ 1 f V)
    (d : Fin r → ℕ+) (φ : ∀ i, Point m → Point (d i))
    (hφ : ∀ i, Bornology.IsBounded (φ i '' V) ∧ S.DefMap V (φ i) ∧ ContDiffOn ℝ 1 (φ i) V) :
    ∃ (n : ℕ+) (g : Point m → Point n), n.val = p.val + ∑ i, (d i).val ∧
      (Bornology.IsBounded (g '' V) ∧ S.DefMap V g ∧ ContDiffOn ℝ 1 g V) ∧
      ∀ y ∈ V, ∀ c, ‖fderiv ℝ g y c‖ ^ 2 =
        ‖fderiv ℝ f y c‖ ^ 2 + ∑ i, ‖fderiv ℝ (φ i) y c‖ ^ 2 := by
  induction r with
  | zero => exact ⟨p,f,by simp,hf,by simp⟩
  | succ r ih =>
    obtain ⟨q,g,hq,hg,he⟩ :=
      ih (fun i ↦ d i.castSucc) (fun i ↦ φ i.castSucc) (fun i ↦ hφ i.castSucc)
    let i := Fin.last r
    refine ⟨⟨_,Nat.add_pos_left q.pos (d i).val⟩,fun y ↦ concatenate (g y) (φ i y),?_,
      concat_data hm hg (hφ i),?_⟩
    · change q.val + (d i).val = _
      rw [hq,Fin.sum_univ_castSucc (n := r),add_assoc]
    · intro y hy c
      have h₁ := (hg.2.2.contDiffAt (ho.mem_nhds hy)).differentiableAt (by norm_num)
      have h₂ := ((hφ i).2.2.contDiffAt (ho.mem_nhds hy)).differentiableAt (by norm_num)
      have h : fderiv ℝ (fun x ↦ concatenate (g x) (φ i x)) y c =
          concatenate (fderiv ℝ g y c) (fderiv ℝ (φ i) y c) :=
        DFunLike.congr_fun ((unpack q (d i)).symm.toContinuousLinearMap.hasFDerivAt.comp y
          (h₁.hasFDerivAt.prodMk h₂.hasFDerivAt)).fderiv c
      change ‖fderiv ℝ (fun x ↦ concatenate (g x) (φ i x)) y c‖ ^ 2 = _
      rw [h,Fourth.norm_cat,he y hy,Fin.sum_univ_castSucc (n := r),add_assoc]


#print axioms concat_data
#print axioms scale_block
#print axioms append_blocks

end DefinableGradient.Bands.Control
