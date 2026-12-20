module

public import DefinableGradient.ReturnDiskGridNet

/-! # Uniform limits of sums of primitives at fixed labels -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.DiskWork
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

variable (C : Comparison) {A X : Set (Point C.m)} {M : ℝ} {r : ℕ}
    {e v f : Fin r → Point C.m × ℝ → ℝ} {d : Fin r → ℝ → ℝ}
    {w : Point C.m × ℝ → ℝ}

/-- Lemma 6.5 (lem:return-work, eq:return-stack). Each primitive
is nonnegative, nondecreasing, and at most the density bound. -/
theorem primitive_range {g : Point C.m × ℝ → ℝ} (hg : Density C.S A M g)
    {y : Point C.m} (hy : y ∈ A) {t : ℝ} (ht : t ∈ Icc 0 1) :
    primitive g y t ∈ Icc 0 M ∧ primitive g y t ≤ primitive g y 1 := by
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hi := WorkPrimitive.increments (D := Function.uncurry (primitive g)) hg
    (fun _ _ _ _ ↦ rfl) y hy
  have h := hi 0 h₀ 1 h₁ zero_le_one
  simp only [Function.uncurry,show primitive g y 0 = 0 from intervalIntegral.integral_same,
    sub_zero,mul_one] at h
  have h' : primitive g y t ≤ primitive g y 1 := sub_nonneg.mp (hi t ht 1 h₁ ht.2).1
  have hp : primitive g y 0 ≤ primitive g y t := sub_nonneg.mp (hi 0 h₀ t ht ht.1).1
  rw [show primitive g y 0 = 0 from intervalIntegral.integral_same] at hp
  exact ⟨⟨hp,h'.trans h.2⟩,h'⟩

/-- Lemma 6.5 (lem:return-work, eq:return-uniform and eq:return-truncate).
The supremum error controls the primitive pointwise, so in particular
the limiting primitive vanishes at zero. -/
theorem primitive_error {g : Point C.m × ℝ → ℝ} {l : ℝ → ℝ} (ha : A ∈ C.T)
    (hg : Density C.S A M g) (hl : MapsTo l (Icc 0 1) (Icc 0 M))
    (hu : Uniform C.T A (primitive g) l) :
    (∀ ε : ℝ, 0 < ε → ∃ V ∈ C.T, V ⊆ A ∧ ∀ y ∈ V, ∀ t ∈ Icc 0 1,
      |primitive g y t - l t| ≤ ε) ∧ l 0 = 0 := by
  have h (ε : ℝ) (hε : 0 < ε) : ∃ V ∈ C.T, V ⊆ A ∧ ∀ y ∈ V, ∀ t ∈ Icc 0 1,
      |primitive g y t - l t| ≤ ε := by
    obtain ⟨V,hV,h⟩ := hu ε hε
    refine ⟨_,C.family.inter_mem ha hV,inter_subset_left,?_⟩
    intro y hy t ht
    have hb : BddAbove ((fun s ↦ |primitive g y s - l s|) '' Icc 0 1) := by
      refine ⟨M,?_⟩
      rintro _ ⟨s,hs,rfl⟩
      obtain ⟨ha,hb⟩ := (primitive_range C hg hy.1 hs).1
      obtain ⟨hc,hd⟩ := hl hs
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have he := h y hy.1 hy.2
    rw [mul_one,Real.norm_eq_abs] at he
    exact (le_csSup hb (mem_image_of_mem _ ht)).trans ((le_abs_self _).trans he)
  refine ⟨h,?_⟩
  by_contra hne
  have hp := abs_pos.mpr hne
  obtain ⟨V,hV,_,he⟩ := h _ (half_pos hp)
  obtain ⟨y,hy⟩ := C.family.member_nonempty hV
  have he' := he y hy 0 (left_mem_Icc.mpr zero_le_one)
  rw [show primitive g y 0 = 0 from intervalIntegral.integral_same,zero_sub,abs_neg] at he'
  exact (half_lt_self hp).not_ge he'

/-- Lemma 6.5 (lem:return-work, after eq:return-truncate). Simultaneously
restrict the finitely many uniform limits to evaluate the sum at arbitrary
fixed labels, allowing the empty sum. -/
theorem sum_limit (ha : A ∈ C.T) (ho : IsOpen A)
    (hf : ∀ i, Density C.S A M (f i)) (hd : ∀ i, MapsTo (d i) (Icc 0 1) (Icc 0 M))
    (hu : ∀ i, Uniform C.T A (primitive (f i)) (d i))
    (t : Fin r → ℝ) (ht : ∀ i, t i ∈ Icc 0 1) :
    FamilyLimit (n := 0) C.T A (fun y ↦ ∑ i, primitive (f i) y (t i)) (∑ i, d i (t i)) := by
  intro ε hε
  let δ := ε / (r + 1)
  have hp : 0 < δ := by unfold δ; positivity
  choose V hV h using fun i ↦ (primitive_error C ha (hf i) (hd i) (hu i)).1 δ hp
  obtain ⟨G,hG,_,_,hs⟩ := WorkOrder.common C ha ho hV
  refine ⟨G,hG,?_⟩
  intro y _ hy
  change y ∈ G at hy
  dsimp only
  rw [mul_one,Real.norm_eq_abs,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i _ ↦ (h i).2 y (hs i hy) (t i) (ht i))).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (by linarith : (r : ℝ) ≤ r + 1) hp.le).trans_eq
    (mul_div_cancel₀ _ (by positivity))

#print axioms primitive_range
#print axioms primitive_error
#print axioms sum_limit

end DefinableGradient.Return.DiskWork
