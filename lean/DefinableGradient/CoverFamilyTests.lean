module

public import DefinableGradient.CoverFamily
public import DefinableGradient.CoverSeparated

/-! # Generic local boundedness, separation and interval tests for scalar fibers -/

@[expose] public section
noncomputable section
open Set WithLp Filter Topology
namespace DefinableGradient.Cover
open Formula Minimum OMinimal

/-- Lemma 2.37 (pre:cover), the test for a fiber meeting an open interval
has a frontier without interior on every positive-dimensional base. -/
theorem family_windows {m : ℕ} {S : OMinimal} {B : Point m → Set ℝ}
    (hm : 0 < m) (hd : ScalarFamily S B) :
    ∀ a b : ℚ, interior (frontier {x | (B x ∩ Ioo (a : ℝ) b).Nonempty}) = ∅ := by
  intro a b
  apply Boundary.empty_frontier_interior S m
  apply exists_real hm (P := fun x y ↦ y ∈ B x ∧ y ∈ Ioo (a : ℝ) b)
  exact (hd.test (Nat.succ_pos _) (first m 1) (second m 1 0)).conj
    ((second m 1 0).inSet S (convex_Ioo _ _))

#print axioms family_windows

/-- Lemma 2.37 (pre:cover), express height and reciprocal gap bounds as polynomial tests,
using the positivity of the selected constant to remove the absolute value. -/
theorem ScalarFamily.separates_test {m : ℕ} {S : OMinimal} {B : Point m → Set ℝ}
    (hd : ScalarFamily S B)
    {k : ℕ} (hk : 0 < k) {x : Point k → Point m} {R : Point k → ℝ} (hx : Tuple x) (hr : Term R) :
    Test S (fun w ↦ Separates (B (x w)) (R w)) := by
  have h₁ : Test S (fun w ↦ ∀ u ∈ B (x w), |u| ≤ R w) := by
    apply all_reals hk
    have hu := second k 1 0
    apply both (hd.test (Nat.succ_pos _) (hx.lift 1) hu)
    apply iff_test ((hu.le (hr.lift 1) S).conj
      (((Formula.const 0).sub hu).le (hr.lift 1) S))
    intro w
    simp only [zero_sub, abs_le']
  have h₂ : Test S (fun w ↦ ∀ u ∈ B (x w), ∀ v ∈ B (x w),
      u ≠ v → 1 ≤ |R w * (u - v)|) := by
    apply all_reals hk
    have hu := second k 1 0
    apply both (hd.test (Nat.succ_pos _) (hx.lift 1) hu)
    apply all_reals (Nat.succ_pos _)
    have hv := second (k + 1) 1 0
    apply both (hd.test (Nat.succ_pos _) ((hx.lift 1).lift 1) hv)
    apply both (((hu.lift 1).eq hv S).neg)
    have he := ((hr.lift 1).lift 1).mul ((hu.lift 1).sub hv)
    apply iff_test (((Formula.const 1).le he S).disj
      ((Formula.const 1).le ((Formula.const 0).sub he) S))
    intro w
    simp only [zero_sub, le_abs]
  apply iff_test (((Formula.const 0).lt hr S).conj (h₁.conj h₂))
  intro w
  unfold Separates
  apply and_congr_right
  intro h
  simp only [abs_mul, abs_of_pos h]

#print axioms ScalarFamily.separates_test

/-- Lemma 2.37 (pre:cover), definable choice of an admissible bound for
every finite fiber. Neither the size of the fibers nor the heights need
be uniformly bounded in advance. -/
theorem family_bound {m : ℕ} {S : OMinimal} {B : Point m → Set ℝ}
    (hm : 0 < m) (hd : ScalarFamily S B) (hf : ∀ x, (B x).Finite) :
    ∃ r : Point m → ℝ, S.DefScalar univ r ∧ ∀ x, Separates (B x) (r x) := by
  let P := fun x : Point m ↦ {r : Point 1 | Separates (B x) (r 0)}
  have hp : Fibers S P := hd.separates_test (Nat.succ_pos _) (first m 1) (second m 1 0)
  have hne (x : Point m) (_ : x ∈ univ) : (P x).Nonempty := by
    obtain ⟨R, hR⟩ := separates_finite (hf x)
    exact ⟨singletonCoord R, hR⟩
  obtain ⟨σ, hσ, hs⟩ := hp.choice hm one_pos (Test.true_test S m) hne
  let r := fun x : Point m ↦ σ x 0
  refine ⟨r, ?_, fun x ↦ hs x trivial⟩
  unfold DefScalar
  have he : singletonCoord ∘ r = σ := by
    ext z i
    rw [Fin.fin_one_eq_zero i]
    rfl
  rwa [he]

#print axioms family_bound

/-- Lemma 2.37 (pre:cover), a dense open domain of local uniform control
of heights and reciprocal gaps in the full family of finite fibers. -/
theorem family_separated {m : ℕ} {S : OMinimal} {B : Point m → Set ℝ}
    (hm : 0 < m) (hd : ScalarFamily S B) (hf : ∀ x, (B x).Finite) :
    ∃ V : Set (Point m), Generic.Good S univ V ∧
      ∀ x ∈ V, ∃ R : ℝ, 0 < R ∧ ∀ᶠ t in 𝓝 x,
        (∀ u ∈ B t, |u| ≤ R) ∧ ∀ u ∈ B t, ∀ v ∈ B t, u ≠ v → 1 ≤ R * |u - v| := by
  obtain ⟨r, hr, hR⟩ := family_bound hm hd hf
  obtain ⟨V, hV, hcont⟩ := Generic.generic_continuous hm isOpen_univ hr
  refine ⟨V, hV, ?_⟩
  intro x hx
  have hc := hcont.continuousAt (hV.op.mem_nhds hx)
  refine ⟨r x + 1, (hR x).1.trans (lt_add_one _), ?_⟩
  filter_upwards [hc.eventually_lt continuousAt_const (lt_add_one _)] with t ht
  exact ⟨fun u hu ↦ ((hR t).2.1 u hu).trans ht.le,
    fun u hu v hv hne ↦ ((hR t).2.2 u hu v hv hne).trans
      (mul_le_mul_of_nonneg_right ht.le (abs_nonneg _))⟩

#print axioms family_separated

end DefinableGradient.Cover

