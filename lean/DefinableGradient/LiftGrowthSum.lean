module

public import DefinableGradient.LiftGrowthIndex

/-! # The signed leading entry dominates the triangular error terms -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Sample
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace
variable (C : DataLift) {b c : Point C.m} {y z v : Point (C.m + 1)}
    {Y : Mat (C.m + 1)} {i : Fin C.q}
    {U S : Set (Point C.m)}
    {E : Point C.m → Mat (C.m + 1)} {l : Fin C.m} {i' j : Fin (C.m + 1)}
    {i₀ : Fin (C.m + 1)} {s : Bool} {t : ℝ}

/-- Lemma 4.11 (nri:pk:lift, eq:lift-growth). At a large maximizing
entry the preceding terms have size at most its signed size divided by R. -/
theorem leading {hij : i₀ ≤ j} (hb : b ∈ large C U E (l, ⟨(i₀, j), hij⟩, s)) :
    let d := polarity s * delta C E l b i₀ j
    scale C < d ∧ ∀ k, i₀ ≤ k → k < j →
      |delta C E l b i₀ k| ≤ (scale C)⁻¹ * d := by
  intro d
  have hr := (constants C).2.1
  have hp := zero_lt_one.trans_le hr
  have ha := hp.trans hb.2.2
  have he : d = scale C ^ (j.val - i₀.val) * alpha C E b := by
    rw [mul_comm]
    exact (div_eq_iff (by positivity)).mp hb.2.1
  rw [he]
  refine ⟨hb.2.2.trans_le (le_mul_of_one_le_left ha.le (one_le_pow₀ hr)),?_⟩
  intro k hi hk
  refine (entry_le C E l b hi).trans ?_
  rw [le_inv_mul_iff₀ hp,← mul_assoc,← pow_succ']
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (by omega)) ha.le

/-- Lemma 4.11 (nri:pk:lift, eq:lift-growth). Isolate the term with
index j. Each remaining entry contributes at worst −μ d/R and there
are at most p such entries. -/
theorem sum_bound {hij : i₀ ≤ j} (hc : c ∈ large C U E (l, ⟨(i₀, j), hij⟩, s))
    (T : Mat (C.m + 1)) (hn : ‖T‖ ≤ mu C) (ht : (mu C)⁻¹ ≤ T j j) :
    let d := polarity s * delta C E l c i₀ j
    d * ((mu C)⁻¹ - (C.m + 1 : ℝ) * mu C / scale C) ≤
      polarity s * ∑ k ∈ Finset.Icc i₀ j, delta C E l c i₀ k * T k j := by
  intro d
  have hm := (constants C).1
  have hr := zero_lt_one.trans_le (constants C).2.1
  obtain ⟨hd,hh⟩ := leading C hc
  have hp : 0 < d := hr.trans hd
  let f := fun k ↦ polarity s * (delta C E l c i₀ k * T k j)
  let L := (scale C)⁻¹ * d * mu C
  let I := (Finset.Icc i₀ j).erase j
  have h₁ : d * (mu C)⁻¹ ≤ f j := by
    unfold f
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left ht hp.le
  have h₂ (k) (hk : k ∈ I) : -L ≤ f k := by
    obtain ⟨hkj,hik⟩ := Finset.mem_erase.mp hk
    obtain ⟨hi,hj⟩ := Finset.mem_Icc.mp hik
    have hs : |polarity s| = 1 := by cases s <;> norm_num [polarity]
    apply (abs_le.mp (show |f k| ≤ L from ?_)).1
    unfold f
    rw [abs_mul,hs,one_mul,abs_mul]
    have ht' : |T k j| ≤ mu C := (Matrix.norm_apply_le_l2_opNorm T k j).trans hn
    exact mul_le_mul (hh k hi (hj.lt_of_ne hkj)) ht' (abs_nonneg _) (by positivity)
  have h₃ : -((C.m + 1 : ℝ) * L) ≤ ∑ k ∈ I, f k := by
    have hle : (I.card : ℝ) ≤ (C.m + 1 : ℝ) := by
      exact_mod_cast (show I.card ≤ C.m + 1 by simpa using Finset.card_le_univ I)
    have hL : 0 ≤ L := by unfold L; positivity
    refine le_trans ?_ (Finset.sum_le_sum h₂)
    rw [Finset.sum_const,nsmul_eq_mul,mul_neg]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hle hL)
  rw [Finset.mul_sum,← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨hij,le_rfl⟩)]
  refine le_trans ?_ (add_le_add h₁ h₃)
  unfold L
  exact le_of_eq (by ring)

#print axioms leading
#print axioms sum_bound

end DefinableGradient.Lift.Sample
