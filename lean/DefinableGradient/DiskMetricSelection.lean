module

public import DefinableGradient.DiskMetricRestriction

/-! # Selecting rows for the chord and normal frame -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:selection), the constant from
Lemma 3.10 in dimension d(k+1) after estimating the two components. -/
theorem factor :
    2 * (4 * C.m * Real.sqrt (count C).val * Real.sqrt (C.k.val + 1)) =
      8 * C.m * (C.k.val + 1) * Real.sqrt (dim C.m C.k).val := by
  have he : ((count C).val : ℝ) = (dim C.m C.k).val * (C.k.val + 1 : ℝ) := by
    change (((dim C.m C.k).val + C.k.val * (dim C.m C.k).val : ℕ) : ℝ) = _
    simp only [Nat.cast_add,Nat.cast_mul]
    ring
  rw [he,Real.sqrt_mul (by positivity)]
  have h := Real.sq_sqrt (by positivity : 0 ≤ (C.k.val + 1 : ℝ))
  linear_combination 8 * C.m * Real.sqrt (dim C.m C.k).val * h

/-- Lemma 3.16 (lem:disk-metric, eq:disk:selection), apply Lemma 3.10
with θ = √(k+1) to all the columns together on the restricted family. -/
theorem selection :
    ∃ i : ℕ+, ∃ τ : ℝ, 0 < τ ∧ τ = 8 * C.m * (C.k.val + 1) * Real.sqrt (dim C.m C.k).val ∧
      ∃ E ∈ C.family, IsOpen E ∧ E ⊆ C.W ∧ ∃ f : Point C.m → Point i,
        Bornology.IsBounded (f '' E) ∧ C.S.DefMap E f ∧ ContDiffOn ℝ 2 f E ∧
        (∀ y ∈ E, ‖gradient C.a y‖ ≤ 1) ∧ ∀ y ∈ E, ∀ z ∈ C.D, ∀ c,
        ‖fderiv ℝ (fun x ↦ w C (x, z)) y c‖ + ‖fderiv ℝ (fun x ↦ C.N (C.b (x, z))) y c‖ ≤
          τ * ‖fderiv ℝ f y c‖ := by
  obtain ⟨O,ho,hO,hs,B,_,h⟩ := open_bounds C
  obtain ⟨hne,hb,hd,hD,hp,hθ⟩ := domain C ho
  let t := Real.sqrt (C.k.val + 1)
  have ht : 1 ≤ t := (Real.le_sqrt zero_le_one (by positivity)).mpr (by
    rw [one_pow]; exact le_add_of_nonneg_left (by positivity))
  have hbound : Bornology.IsBounded (stack C '' (O ×ˢ C.D)) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨t * B,?_⟩
    rintro _ ⟨⟨y,z⟩,hx,rfl⟩
    exact append_upper _ _ (h y hx.1 z hx.2).1
  have hh (y) (hy : y ∈ O) (z) (hz : z ∈ C.D) :=
    stacked C (hs hy) hz (h y hy z hz).2.2
  obtain ⟨E,⟨he,he'⟩,heO,i,f,hfb,hfd,hfc,hf⟩ :=
    differential_rows_original C.S ⟨C.m,C.positiveDim⟩ C.k (count C) O _ (family_on C ho hO)
      C.D hne hb hD (O ×ˢ C.D) (prod_mono Subset.rfl (subset_univ _)) (hO.prod hd) hp
      Subset.rfl (stack C) ((stack_regular C).mono (prod_mono hs Subset.rfl)) (stack_def C ho hs)
      hbound (fun _ ↦ t) (hθ t) (fun y hy z hz ↦ ⟨ht,(hh y hy z hz).1⟩)
  obtain ⟨z₀,hz₀⟩ := hne
  have hm : 0 < C.m := C.positiveDim
  have hd' := (dim C.m C.k).pos
  refine ⟨i,_,?_,rfl,E,he,heO,he'.trans hs,f,hfb,hfd,hfc,
    fun y hy ↦ (h y (he' hy) z₀ hz₀).2.1,?_⟩
  · positivity
  intro y hy z hz c
  refine ((hh y (he' hy) z hz).2 c).trans ?_
  rw [← factor C,mul_assoc 2]
  exact mul_le_mul_of_nonneg_left (hf y hy z hz c) (by norm_num)

#print axioms factor
#print axioms selection

end DefinableGradient.NormalChart.DiskMetric
