module

public import DefinableGradient.WorkOrderPath

/-! # Control of endpoint gains by the grid -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Reserve) {V W : Set (Point C.m)} {r : ℕ} {M : ℝ}
    {e f v : Fin r → Point C.m × ℝ → ℝ} {d : Fin r → ℝ → ℝ}
variable {s t x : ℝ} {γ : ℝ → Point C.m × Point C.k}

/-- Theorem 3.32 (nri:tilted:order, eq:work-grid-exclusion).
The cuts exclude a strict crossing of θ. Thus a whole cell
between the initial and final labels has equal endpoint limits. -/
theorem grid_exclusion (hw : W ∈ C.T) (ho : IsOpen V) (hs : W ⊆ V)
    (hst : s < t) (hγ : ProfileTrajectory C.DK C.Y C.Z W s t γ)
    (he : ∀ i, ContDiffOn ℝ 2 (e i) (V ×ˢ Ioo 0 1))
    (hcut : ∀ i, ∀ y ∈ V, ∀ E : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1,
      (v i (y, E) < t ↔ E < e i (y, t)) ∧ (t < v i (y, E) ↔ e i (y, t) < E))
    (hi : ∀ i, ∀ a ∈ Icc 0 1, ∀ b ∈ Icc 0 1, a ≤ b →
      d i b - d i a ∈ Icc 0 (M * (b - a)))
    {N : ℕ+} {θ : grid d N → ℝ} (hθ : ∀ p : grid d N,
      θ p ∈ Ioo (node N p.val.2.val) (node N (p.val.2.val + 1)) ∧
      ∀ z ∈ C.visits W, C.H z = e p.val.1 (z.1, θ p) →
        contact C.toComparison (e p.val.1) z (θ p) < 0)
    (i : Fin r) (j : ℕ) (hj : j < N.val)
    (hl : v i ((γ s).1, C.H (γ s)) ≤ node N j)
    (hr : node N (j + 1) ≤ v i ((γ t).1, C.H (γ t))) :
    d i (node N j) = d i (node N (j + 1)) := by
  obtain ⟨ha,hb,hle,_⟩ := node_bounds N hj
  apply (sub_nonneg.mp (hi i _ ha _ hb hle.le).1).eq_of_not_lt
  intro hlt
  let p : grid d N := ⟨(i,⟨j,hj⟩),hlt⟩
  obtain ⟨hpos,hneg⟩ := hθ p
  have hmem : θ p ∈ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo ha.1 hb.2 hpos
  have h₁ := hcut i _ (hs (hγ.2.2.1 (left_mem_Icc.mpr hst.le)).1) (C.H (γ s)) _ hmem
  have h₂ := hcut i _ (hs (hγ.2.2.1 (right_mem_Icc.mpr hst.le)).1) (C.H (γ t)) _ hmem
  exact exclude_crossing C hw ho hs hst hγ (he i) hmem hneg
    (h₁.1.mp (hl.trans_lt hpos.1)) (h₂.2.mp (hpos.2.trans_le hr))

/-- Theorem 3.32 (nri:tilted:order, eq:work-grid-exclusion).
Two partial cells and two endpoint approximation errors cost
at most 4M/N for each band. -/
theorem grid_gain (hw : W ∈ C.T) (ho : IsOpen V) (hs : W ⊆ V) (hM : 1 ≤ M)
    (hst : s < t) (hγ : ProfileTrajectory C.DK C.Y C.Z W s t γ)
    (he : ∀ i, ContDiffOn ℝ 2 (e i) (V ×ˢ Ioo 0 1))
    (hv : ∀ i, MapsTo (v i) (V ×ˢ univ) (Icc 0 1))
    (hcut : ∀ i, ∀ y ∈ V, ∀ E : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1,
      (v i (y, E) < t ↔ E < e i (y, t)) ∧ (t < v i (y, E) ↔ e i (y, t) < E))
    (hi : ∀ i, ∀ a ∈ Icc 0 1, ∀ b ∈ Icc 0 1, a ≤ b →
      d i b - d i a ∈ Icc 0 (M * (b - a)))
    {N : ℕ+} {θ : grid d N → ℝ} (hθ : ∀ p : grid d N,
      θ p ∈ Ioo (node N p.val.2.val) (node N (p.val.2.val + 1)) ∧
      ∀ z ∈ C.visits W, C.H z = e p.val.1 (z.1, θ p) →
        contact C.toComparison (e p.val.1) z (θ p) < 0)
    (herr : ∀ i, ∀ y ∈ W, ∀ u ∈ Icc 0 1, |primitive (f i) y u - d i u| ≤ M / N.val) :
    work f v ((γ t).1, C.H (γ t)) - work f v ((γ s).1, C.H (γ s)) ≤
      4 * r * M / N.val := by
  have h₁ := (hγ.2.2.1 (left_mem_Icc.mpr hst.le)).1
  have h₂ := (hγ.2.2.1 (right_mem_Icc.mpr hst.le)).1
  unfold work
  rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.sum_le_sum (g := fun _ ↦ 4 * M / N.val) ?_) ?_
  · intro i _
    have hx := hv i (show ((γ s).1, C.H (γ s)) ∈ _ from ⟨hs h₁,trivial⟩)
    have hy := hv i (show ((γ t).1, C.H (γ t)) ∈ _ from ⟨hs h₂,trivial⟩)
    have hl := limit_gain N (zero_le_one.trans hM) hx hy (hi i)
      (grid_exclusion C hw ho hs hst hγ he hcut hi hθ i)
    rw [mul_div_assoc] at hl ⊢
    dsimp only
    linarith only [hl,(abs_le.mp (herr i _ h₁ _ hx)).1,(abs_le.mp (herr i _ h₂ _ hy)).2]
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by ring)

#print axioms grid_exclusion
#print axioms grid_gain

end DefinableGradient.Levels.WorkOrder
