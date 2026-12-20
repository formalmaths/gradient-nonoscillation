module

public import DefinableGradient.WorkOrderPartition

/-! # Velocity control along a profile trajectory -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Reserve) {V W : Set (Point C.m)} {r : ℕ} {M : ℝ}
    {e f v : Fin r → Point C.m × ℝ → ℝ} {d : Fin r → ℝ → ℝ}
variable {s t x : ℝ} {γ : ℝ → Point C.m × Point C.k}

variable {k : ℕ} {g : Fin k → Point C.m → ℝ} {τ : Fin k → Point C.m → Point C.k}
    {α β : Fin r → Point C.m → ℝ} {σ : Fin r → Point C.m × ℝ → Point C.k}
    {q : ℕ+} {l : Point C.m → Point q} {B R : ℝ}

/-- Theorem 3.32 (nri:tilted:order, eq:work-first-packet).
Read off the individual terms without requiring nonempty index sets. -/
theorem row_parts {p u : ℝ} {a : Fin k → ℝ} {b : Fin r → ℝ}
    (hp : 0 ≤ p) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h : p + ∑ j, a j + ∑ i, b i ≤ u) :
    p ≤ u ∧ (∀ j, a j ≤ u) ∧ ∀ i, p + b i ≤ u := by
  have h₁ := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ ha i)
  have h₂ := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ hb i)
  have h₃ := (le_add_of_nonneg_right h₂).trans h
  refine ⟨(le_add_of_nonneg_right h₁).trans h₃,fun j ↦ ?_,fun i ↦ ?_⟩
  · exact (Finset.single_le_sum (fun i _ ↦ ha i) (Finset.mem_univ j)).trans
      ((le_add_of_nonneg_left hp).trans h₃)
  · exact (add_le_add (le_add_of_nonneg_right h₁)
      (Finset.single_le_sum (fun j _ ↦ hb j) (Finset.mem_univ i))).trans h

/-- Theorem 3.32 (nri:tilted:order, eq:work-velocities).
Chain rule for ℓ and both packet estimates along the base path. -/
theorem path_speed
    (hs : V ⊆ C.V) (hγ : ProfileTrajectory C.DK C.Y C.Z V s t γ)
    (hj : ∀ y ∈ C.V, ∀ c, ∀ v ∈ Ioo (0 : ℝ) 1,
      ‖fderiv ℝ C.ψ y c‖ + ∑ i, ‖fderiv ℝ (τ i) y c‖ +
        ∑ i, ‖fderiv ℝ (fun x ↦ σ i (x, v)) y c‖ ≤ ‖fderiv ℝ C.j y c‖)
    (ho : IsOpen V) (hl : ContDiffOn ℝ 2 l V)
    (hlast : ∀ y ∈ V, ∀ c,
      ‖fderiv ℝ C.j y c‖ + ∑ i, (∫ v in (0 : ℝ)..1, |fderiv ℝ (fun a ↦ f i (a, v)) y c|) ≤
        ‖fderiv ℝ l y c‖)
    (hx : x ∈ Ioo s t) :
    let z := γ x
    let b := ‖deriv (l ∘ Prod.fst ∘ γ) x‖
    C.p z ≤ b ∧ ‖fderiv ℝ C.j z.1 (C.Y z)‖ ≤ b ∧
    (∀ j, ‖fderiv ℝ (τ j) z.1 (C.Y z)‖ ≤ b) ∧
    (∀ i, ∀ v ∈ Ioo (0 : ℝ) 1, ‖fderiv ℝ (fun a ↦ σ i (a, v)) z.1 (C.Y z)‖ ≤ b) ∧
    (∑ i, ∫ v in (0 : ℝ)..1,
      |fderiv ℝ (fun a ↦ f i (a, v)) z.1 (deriv (Prod.fst ∘ γ) x)|) ≤ b := by
  intro z b
  have hx' := Ioo_subset_Icc_self hx
  have hy : z.1 ∈ V := (hγ.2.2.1 hx').1
  have hd := (velocities C hγ hx).1
  have hl' := (hl.contDiffAt (ho.mem_nhds hy)).differentiableAt (by norm_num)
  have hh := (hlast _ hy (C.Y z)).trans_eq
    (congrArg norm (hl'.hasFDerivAt.comp_hasDerivAt x hd).deriv.symm)
  have hjb : ‖fderiv ℝ C.j z.1 (C.Y z)‖ ≤ b := by
    refine (le_add_of_nonneg_right (Finset.sum_nonneg ?_)).trans hh
    exact fun _ _ ↦ intervalIntegral.integral_nonneg zero_le_one (fun _ _ ↦ abs_nonneg _)
  have parts (v) (h : v ∈ Ioo (0 : ℝ) 1) :=
    row_parts (norm_nonneg _) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      ((hj _ (hs hy) (C.Y z) v h).trans hjb)
  have hm := parts (1/2) (by constructor <;> norm_num)
  refine ⟨(C.speed z (hγ.1 hx')).trans_le hm.1,hjb,hm.2.1,?_,?_⟩
  · exact fun i v h ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans ((parts v h).2.2 i)
  · rw [hd.deriv]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans hh

#print axioms row_parts
#print axioms path_speed

end DefinableGradient.Levels.WorkOrder
