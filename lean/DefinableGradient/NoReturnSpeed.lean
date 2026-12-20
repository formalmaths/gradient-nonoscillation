module

public import DefinableGradient.NoReturnMax

/-! # Definability and bounds of the fiber maximum -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Barrier.NoReturn
open NormalChart OMinimal Formula Minimum

variable {S : OMinimal} {m : ℕ} {U : Set (Point m)} {f g : Point m → ℝ}

/-- Lemma 2.59 (nri:s2:noreturn), scalar addition in the fiber bounds. -/
theorem sum_def (hf : S.DefScalar U f) (hg : S.DefScalar U g) :
    S.DefScalar U (fun x ↦ f x + g x) :=
  combine hf hg (fun a b t ↦ t = a + b) (fun a b t ↦ t.eq (a.add b) S) (fun _ _ _ ↦ Iff.rfl)

/-- Lemma 2.59 (nri:s2:noreturn), constant on the same domain as a scalar map. -/
theorem const_def (hf : S.DefScalar U f) (c : ℝ) : S.DefScalar U (fun _ ↦ c) :=
  combine hf hf (fun _ _ t ↦ t = c) (fun _ _ t ↦ t.eq (Formula.const c) S) (fun _ _ _ ↦ Iff.rfl)

variable (C : Normal)

/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:fiber-bound), a definable maximum. Test upper bounds
on the whole closed radius ball using its scalar radius and the graph of the cost. -/
theorem max_def : C.S.DefScalar (base C) (fiberMax C) := by
  have hd := (dim C.m C.k).pos
  have hf : C.S.DefScalar (disk C) (size C) :=
    sum_def (length_def hd (field_data C).2) (op_def hd hd (matrix_data C).2)
  apply by_bounds
  intro n hn x r hx hr
  have ht : Test C.S (fun z ↦ ∃ a : ℝ, (x z ∈ base C ∧ a = radius C (x z)) ∧
      ∀ y : Point C.k, ‖y‖ ^ 2 ≤ a ^ 2 → ∀ s : ℝ, (concatenate (x z) y ∈ disk C ∧
        s = size C (concatenate (x z) y)) → s ≤ r z) := by
    apply exists_real hn
    apply Test.conj (ScalarCounts.value_test (Nat.succ_pos _) (radius_positive C).1
      (hx.lift 1) (second _ 1 0))
    apply all_points (Nat.succ_pos _) C.k.pos
    apply both ((second _ _).sq.le (((second _ 1 0).lift _).sq) C.S)
    apply all_reals (Nat.add_pos_left (Nat.succ_pos _) _)
    exact both (ScalarCounts.value_test (Nat.succ_pos _) hf
        ((((hx.lift 1).lift _).cat (second _ _)).lift 1) (second _ 1 0))
      ((second _ 1 0).le (((hr.lift 1).lift _).lift 1) C.S)
  apply iff_test ht
  intro z
  constructor
  · rintro ⟨_,⟨hb,rfl⟩,h⟩
    obtain ⟨v,he⟩ := (max_attained C _ hb).1
    have hv := sample_mem C _ hb v
    exact ⟨hb,he.trans_le (h _ (pow_le_pow_left₀ (norm_nonneg _) hv 2) _
      ⟨(radius_ball C _ hb _ hv).1,rfl⟩)⟩
  · rintro ⟨hb,hle⟩
    refine ⟨_,⟨hb,rfl⟩,fun y hy s hs ↦ ?_⟩
    have hv := (sq_le_sq₀ (norm_nonneg _) ((radius_positive C).2.2 _ hb).le).mp hy
    exact hs.2.trans_le (((max_attained C _ hb).2 y hv).trans hle)

/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:fiber-bound), all properties of the exact function V. -/
theorem speed_data :
    C.S.DefScalar (base C) (speed C) ∧ ContinuousOn (speed C) (base C) ∧
    ∀ b ∈ base C, 1 ≤ speed C b ∧ ∀ y : Point C.k, ‖y‖ ≤ radius C b →
      ‖field C (concatenate b y)‖ ≤ speed C b ∧ ‖derMatrix C (concatenate b y)‖ ≤ speed C b := by
  refine ⟨sum_def (const_def (max_def C) 1) (max_def C),continuousOn_const.add (max_cont C),?_⟩
  intro b hb
  obtain ⟨⟨v,he⟩,h⟩ := max_attained C b hb
  constructor
  · rw [speed,he,sample]
    unfold size
    exact le_add_of_nonneg_right (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro y hy
  have hl : size C (concatenate b y) ≤ speed C b :=
    (h y hy).trans (le_add_of_nonneg_left zero_le_one)
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hl,
    (le_add_of_nonneg_left (norm_nonneg _)).trans hl⟩

#print axioms sum_def
#print axioms const_def
#print axioms max_def
#print axioms speed_data

end DefinableGradient.Barrier.NoReturn
