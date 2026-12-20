module

public import DefinableGradient.WorkOrderGridGain

/-! # Uniform bound on upward change of completed work -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Reserve) {V W : Set (Point C.m)} {r : ℕ} {M : ℝ}
    {e f v : Fin r → Point C.m × ℝ → ℝ} {d : Fin r → ℝ → ℝ}

/-- Theorem 3.32 (nri:tilted:order, it:work-no-up).
The prescribed mesh fineness gives one common restriction for
all profile trajectories and all closed time intervals. -/
theorem no_up (hv : V ∈ C.T) (ho : IsOpen V) (hM : 1 ≤ M)
    (he : ∀ i, ContDiffOn ℝ 2 (e i) (V ×ˢ Ioo 0 1))
    (hmap : ∀ i, MapsTo (v i) (V ×ˢ univ) (Icc 0 1))
    (hcut : ∀ i, ∀ y ∈ V, ∀ E : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1,
      (v i (y, E) < t ↔ E < e i (y, t)) ∧ (t < v i (y, E) ↔ e i (y, t) < E))
    (hd : ∀ i, ContinuousOn (d i) (Icc 0 1) ∧
      ContinuousOn (Function.uncurry (primitive (f i))) (C.V ×ˢ Icc 0 1) ∧
      Uniform C.T C.V (primitive (f i)) (d i))
    (hi : ∀ i, ∀ a ∈ Icc 0 1, ∀ b ∈ Icc 0 1, a ≤ b →
      d i b - d i a ∈ Icc 0 (M * (b - a)))
    (hcontact : ∀ i, ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1, s < t → d i s < d i t →
    ∃ l ∈ Ioo s t, ∃ h ∈ Ioo s t, ∃ W ∈ C.T, l < h ∧ W ⊆ V ∧
      ∀ z ∈ C.visits W, ∀ v ∈ Icc l h, C.H z = e i (z.1, v) →
        contact C.toComparison (e i) z v ≤ -‖C.Astar (z.1, e i (z.1, v))‖ ^ 2 / 4 ∧
          -‖C.Astar (z.1, e i (z.1, v))‖ ^ 2 / 4 < 0) :
    ∀ ε : ℝ, 0 < ε → ∃ W ∈ C.T, W ⊆ V ∧
    ∀ s t : ℝ, s < t → ∀ γ, ProfileTrajectory C.DK C.Y C.Z W s t γ →
      work f v ((γ t).1, C.H (γ t)) - work f v ((γ s).1, C.H (γ s)) ≤ ε := by
  intro ε hε
  have hm := zero_lt_one.trans_le hM
  obtain ⟨n,hn⟩ := exists_nat_gt (4 * (r + 1 : ℝ) * M / ε)
  have hn' := lt_trans (by positivity : 0 < 4 * (r + 1 : ℝ) * M / ε) hn
  let N : ℕ+ := ⟨n,by exact_mod_cast hn'⟩
  obtain ⟨W,hw,hs,herr,θ,hθ⟩ := grid_sign C hv ho hM N hd hcontact
  refine ⟨W,hw,hs,?_⟩
  intro s t hst γ hγ
  refine (grid_gain C hw ho hs hM hst hγ he hmap hcut hi hθ herr).trans ?_
  change 4 * r * M / (n : ℝ) ≤ ε
  exact ((div_lt_iff₀ hn').mpr (by linarith [(div_lt_iff₀ hε).mp hn])).le

#print axioms no_up

end DefinableGradient.Levels.WorkOrder
