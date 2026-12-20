module

public import DefinableGradient.AnnulusDomain

/-! # Regularity and bounds for the normalized height -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Annulus
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) {q : ℕ+} {j : Point (C.m + 1) → Point q}
    {D G : Set ℝ} {O E Z : Set (Point (C.m + 1))}
    {A W : Set (Point C.m)} {a : Point C.m → ℝ}

/-- Lemma 4.9 (lem:annulus-transfer), the positive ratio on Y. -/
def quotient {m : ℕ} (a : Point m → ℝ) (y : Point (m + 1)) :=
  (a (base y))⁻¹ * Lift.last y

/-- Lemma 4.9 (lem:annulus-transfer, eq:annulus-last). The scalar ratio
is positive and continuously differentiable. The normalized ratio has
values in the unit interval, is definable and is continuously differentiable. -/
theorem height_data (ha : a ∈ C.accessed) (hA : A ∈ C.baseFamily)
    (hc : ContDiffOn ℝ 3 a A) (hd : C.S.DefSet O) (hs : O ⊆ cylinder A (Ioo 0 1)) :
    (∀ y ∈ O, 0 < quotient a y ∧
      height a y = quotient a y * (1 + (quotient a y)^2) ^ (-(1 / 2) : ℝ)) ∧
    ContDiffOn ℝ 1 (quotient a) O ∧
    Bornology.IsBounded ((singletonCoord ∘ height a) '' O) ∧
    C.S.DefScalar O (height a) ∧ ContDiffOn ℝ 1 (singletonCoord ∘ height a) O := by
  have hp (y) (hy : y ∈ O) : 0 < a (base y) := ha.1.1 _ (hA.1 (hs hy).1)
  have ht (y) (hy : y ∈ O) : 0 < Lift.last y := (hs hy).2.1
  have h₁ : ContDiffOn ℝ 1 (a ∘ base) O :=
    (hc.of_le (by norm_num)).comp (unpack C.m 1).contDiff.fst.contDiffOn
      (fun _ h ↦ (hs h).1)
  have h₂ : ContDiffOn ℝ 1 (@Lift.last C.m) O :=
    (EuclideanSpace.proj (Fin.last C.m) : Point (C.m + 1) →L[ℝ] ℝ).contDiff.contDiffOn
  have hl (y) (hy : y ∈ O) : 0 < (Lift.last y)^2 + (a (base y))^2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hp y hy))
  refine ⟨fun y hy ↦ ⟨mul_pos (inv_pos.mpr (hp y hy)) (ht y hy),
    last_eq_ratio _ _ (hp y hy)⟩,(h₁.inv (fun y hy ↦ (hp y hy).ne')).mul h₂,
    ?_,height_def C ha hA hd hs,?_⟩
  · refine isBounded_iff_forall_norm_le.mpr ⟨1,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    change ‖Barrier.scalarIsometry (height a y)‖ ≤ 1
    rw [Barrier.scalarIsometry.norm_map,height,Real.norm_of_nonneg
      (div_nonneg (ht y hy).le (Real.sqrt_nonneg _)),div_le_iff₀
      (Real.sqrt_pos_of_pos (hl y hy)),one_mul]
    exact (Real.le_sqrt (ht y hy).le (hl y hy).le).mpr (le_add_of_nonneg_right (sq_nonneg _))
  apply Barrier.scalarIsometry.toContinuousLinearMap.contDiff.comp_contDiffOn
  exact h₂.div (((h₂.pow 2).add (h₁.pow 2)).sqrt (fun y hy ↦ (hl y hy).ne'))
    (fun y hy ↦ (Real.sqrt_pos_of_pos (hl y hy)).ne')

/-- Lemma 4.9 (lem:annulus-transfer, eq:annulus-last). Append the
normalized coordinate to the prescribed list on Y. -/
theorem list_data (ha : a ∈ C.accessed) (hA : A ∈ C.baseFamily)
    (hc : ContDiffOn ℝ 3 a A) (hd : C.S.DefSet O) (hs : O ⊆ cylinder A (Ioo 0 1))
    (hf : Bornology.IsBounded (input C j '' O) ∧ C.S.DefMap O (input C j) ∧
      ContDiffOn ℝ 1 (input C j) O) :
    ContDiffOn ℝ 1 (quotient a) O ∧ Bornology.IsBounded (list C j a '' O) ∧
      C.S.DefMap O (list C j a) ∧ ContDiffOn ℝ 1 (list C j a) O := by
  have h := height_data C ha hA hc hd hs
  exact ⟨h.2.1,append (Nat.succ_pos _) hf h.2.2⟩

#print axioms quotient
#print axioms height_data
#print axioms list_data

end DefinableGradient.Lift.Annulus
