module

public import DefinableGradient.WorkOrderRows

/-! # Concatenation of the position blocks -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable {m r : ℕ} {V : Set (Point m)} {S : OMinimal} {p : ℕ+} {f : Point m → Point p}

/-- Theorem 3.32 (nri:tilted:order, eq:work-position-packet).
Scaling a block by a nonnegative real constant. -/
theorem scale_block (ho : IsOpen V) (hf : Bornology.IsBounded (f '' V) ∧
    S.DefMap V f ∧ ContDiffOn ℝ 2 f V) {a : ℝ} (ha : 0 ≤ a) :
    let g := fun x ↦ a • f x
    (Bornology.IsBounded (g '' V) ∧ S.DefMap V g ∧ ContDiffOn ℝ 2 g V) ∧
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

/-- Theorem 3.32 (nri:tilted:order, eq:work-position-packet).
Append the blocks in their index order. Both the dimension and the
squared derivative norm add, including for an empty list. -/
theorem append_blocks (hm : 0 < m) (ho : IsOpen V)
    (hf : Bornology.IsBounded (f '' V) ∧ S.DefMap V f ∧ ContDiffOn ℝ 2 f V)
    (d : Fin r → ℕ+) (φ : ∀ i, Point m → Point (d i))
    (hφ : ∀ i, Bornology.IsBounded (φ i '' V) ∧ S.DefMap V (φ i) ∧ ContDiffOn ℝ 2 (φ i) V) :
    ∃ (n : ℕ+) (g : Point m → Point n), n.val = p.val + ∑ i, (d i).val ∧
      (Bornology.IsBounded (g '' V) ∧ S.DefMap V g ∧ ContDiffOn ℝ 2 g V) ∧
      ∀ y ∈ V, ∀ c, ‖fderiv ℝ g y c‖ ^ 2 =
        ‖fderiv ℝ f y c‖ ^ 2 + ∑ i, ‖fderiv ℝ (φ i) y c‖ ^ 2 := by
  induction r with
  | zero => exact ⟨p,f,by simp,hf,by simp⟩
  | succ r ih =>
    obtain ⟨q,g,hq,hg,he⟩ :=
      ih (fun i ↦ d i.castSucc) (fun i ↦ φ i.castSucc) (fun i ↦ hφ i.castSucc)
    let i := Fin.last r
    refine ⟨⟨_,Nat.add_pos_left q.pos (d i).val⟩,fun y ↦ concatenate (g y) (φ i y),?_,
      DiskMetric.concat_data hm hg (hφ i),?_⟩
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

/-- Theorem 3.32 (nri:tilted:order, eq:work-first-packet).
Cauchy–Schwarz applied with exactly 1+s+r terms. -/
theorem position_sum {s : ℕ} (x : ℝ) (u : Fin s → ℝ) (v : Fin r → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (he : a ^ 2 = x ^ 2 + ∑ i, u i ^ 2 + ∑ j, v j ^ 2) :
    x + ∑ i, u i + ∑ j, v j ≤ Real.sqrt (1 + (s : ℝ) + r) * a := by
  let b : (Unit ⊕ Fin s) ⊕ Fin r → ℝ := Sum.elim (Sum.elim (fun _ ↦ x) u) v
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) b
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),he]
  simpa [b,Fintype.sum_sum_type] using h

#print axioms position_sum
#print axioms scale_block
#print axioms append_blocks

end DefinableGradient.Levels.WorkOrder
