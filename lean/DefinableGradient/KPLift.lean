module

public import DefinableGradient.FourthCoordinate
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The Lipschitz constant and length of a lifted path -/

@[expose] public section
noncomputable section
open Set
open scoped NNReal
namespace DefinableGradient.KP

local notation "I" => Icc (0 : ℝ) 1

/-- Lemma 2.37 (pre:cover, eq:graph-length, Kurdyka–Parusiński Lemma 1.1).
The squared distance after adjoining one real coordinate is the sum of
the squared base and height distances, including a point base. -/
theorem lift_norm_sq {m : ℕ} (x y : Point m) (a b : ℝ) :
    ‖concatenate y (singletonCoord b) - concatenate x (singletonCoord a)‖ ^ 2 =
      ‖y - x‖ ^ 2 + ‖b - a‖ ^ 2 := by
  rw [Fourth.cat_sub, Fourth.norm_cat]
  congr 1
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  rfl

/-- Lemma 2.37 (pre:cover, eq:graph-length, Kurdyka–Parusiński Lemma 1.1).
When the prescribed height change dominates, keep its squared contribution
separate. Otherwise the height speed is bounded by C times the base speed. -/
theorem lift_constant {C u : ℝ} (hc : 0 ≤ C) (hu : 0 ≤ u) (v : ℝ) :
    u ^ 2 + max (C * u) v ^ 2 ≤ ((C + 1) * u) ^ 2 + v ^ 2 := by
  rcases max_choice (C * u) v with h | h
  · rw [h, add_mul, one_mul, add_sq]
    linarith [mul_nonneg (mul_nonneg hc hu) hu, sq_nonneg v]
  · rw [h]
    exact add_le_add_left (pow_le_pow_left₀ hu
      (le_mul_of_one_le_left hu (le_add_of_nonneg_left hc)) 2) _

/-- Lemma 2.37 (pre:cover, eq:graph-length, Kurdyka–Parusiński Lemma 1.1).
The lift from m to m + 1 has constant (C + 1)^m times the endpoint
distance. For m = 0 the base distance vanishes. -/
theorem lift_lipschitz {m : ℕ} {C : ℝ≥0} {α : ℝ → Point m} {g : ℝ → ℝ}
    {x y : Point m} {a b : ℝ}
    (hα : LipschitzOnWith ((C + 1) ^ (m - 1) * ‖y - x‖₊) α I)
    (hg : LipschitzOnWith (max (C * ((C + 1) ^ (m - 1) * ‖y - x‖₊)) ‖b - a‖₊) g I) :
    LipschitzOnWith ((C + 1) ^ m *
      ‖concatenate y (singletonCoord b) - concatenate x (singletonCoord a)‖₊)
      (fun t ↦ concatenate (α t) (singletonCoord (g t))) I := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  have h₁ := hα.dist_le_mul s hs t ht
  have h₂ := hg.dist_le_mul s hs t ht
  simp only [NNReal.coe_max, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_add,
    NNReal.coe_one, coe_nnNorm, dist_eq_norm] at h₁ h₂ ⊢
  let u := ((C : ℝ) + 1) ^ (m - 1) * ‖y - x‖
  have hu : 0 ≤ u := by unfold u; positivity
  have he : ((C : ℝ) + 1) * u = ((C : ℝ) + 1) ^ m * ‖y - x‖ := by
    unfold u
    cases m with
    | zero => rw [Subsingleton.elim y x, sub_self, norm_zero]; simp
    | succ k => rw [Nat.succ_sub_one, pow_succ', mul_assoc]
  have hl := lift_constant C.coe_nonneg hu ‖b - a‖
  rw [he] at hl
  have hv : ‖b - a‖ ^ 2 ≤ (((C : ℝ) + 1) ^ m * ‖b - a‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (le_add_of_nonneg_left C.coe_nonneg))) 2
  apply le_of_sq_le_sq _ (by positivity)
  rw [lift_norm_sq, mul_pow, mul_pow, lift_norm_sq]
  refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
    (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)).trans ?_
  rw [mul_pow _ ‖s - t‖, mul_pow _ ‖s - t‖, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine hl.trans ((add_le_add le_rfl hv).trans_eq ?_)
  rw [mul_pow, mul_pow, mul_add]

/-- Lemma 2.37 (pre:cover, eq:graph-length). On the unit interval a
Lipschitz path has finite length bounded by its Lipschitz constant. -/
theorem length_of_lipschitz {m : ℕ} {α : ℝ → Point m} {H : ℝ≥0}
    (hα : LipschitzOnWith H α I) :
    eVariationOn α I < ⊤ ∧ (eVariationOn α I).toReal ≤ H := by
  have h : eVariationOn α I ≤ H := by
    simpa using hα.comp_eVariationOn_le (mapsTo_id I)
  exact ⟨h.trans_lt ENNReal.coe_lt_top, by
    simpa using ENNReal.toReal_mono ENNReal.coe_ne_top h⟩

#check @lift_norm_sq
#check @lift_constant
#check @lift_lipschitz
#check @length_of_lipschitz
#print axioms lift_norm_sq
#print axioms lift_constant
#print axioms lift_lipschitz
#print axioms length_of_lipschitz

end DefinableGradient.KP
