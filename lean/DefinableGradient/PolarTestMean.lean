module

public import DefinableGradient.PolarTestLimit

/-! # Mean value obstruction to large polar derivatives -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.PolarTests
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits FrameWeighted

variable (C : Data) {A Y : Set (Point (C.m + 1))} {j : Point (C.m + 1) → ℝ}
    {e : Point (C.m + 1)} {ε σ t : ℝ}

/-- Lemma 4.4 (lem:polar-type, eq:polar-segment). The signed
partial derivative forces variation at least ε/4 between the two
endpoints of the same positive coordinate half-segment. -/
theorem no_large (ha : A ∈ C.polarFamily) (ho : IsOpen A)
    (hb : Bornology.IsBounded (j '' A)) (hd : C.S.DefScalar A j)
    (hc : ContDiffOn ℝ 1 j A) (he : ‖e‖ = 1) (hσ : σ = -1 ∨ σ = 1) (hε : 0 < ε) :
    {z ∈ A | ε ≤ z (Fin.last C.m) * (σ * D j e z)} ∉ C.polarFamily := by
  intro hy
  obtain ⟨p,hp⟩ := scalar_limit C ha hb hd
  obtain ⟨t,ht,hs⟩ := segment C ((complete C).inter_mem hy (hp ε hε)) he
  let x := fun v : ℝ ↦ C.Q t + (C.ρ t * v) • e
  have hhalf : (0 : ℝ) < 1/2 := by norm_num
  have hder (v : ℝ) (hv : v ∈ Icc (0 : ℝ) (1/2)) :
      HasDerivAt (j ∘ x) (C.ρ t * D j e (x v)) v :=
    FrameWeighted.line ((hc.contDiffAt (ho.mem_nhds (hs v hv).1.1.1)).differentiableAt
      one_ne_zero)
  obtain ⟨v,hv,hm⟩ := exists_hasDerivAt_eq_slope (j ∘ x) (fun v ↦ C.ρ t * D j e (x v))
    hhalf (fun v h ↦ (hder v h).continuousAt.continuousWithinAt)
    (fun v h ↦ hder v (Ioo_subset_Icc_self h))
  have h := hs v (Ioo_subset_Icc_self hv)
  have hpos : 0 < (x v) (Fin.last C.m) := (ha.1 h.1.1.1).2
  have hD : 0 < σ * D j e (x v) :=
    pos_of_mul_pos_right (hε.trans_le h.1.1.2) hpos.le
  have hl : ε ≤ 2 * C.ρ t * (σ * D j e (x v)) :=
    h.1.1.2.trans (mul_le_mul_of_nonneg_right h.2 hD.le)
  have hmean : C.ρ t * D j e (x v) = 2 * (j (x (1/2)) - j (x 0)) := by
    rw [hm]
    simp only [Function.comp_apply,sub_zero]
    ring
  have hlow : ε/4 ≤ σ * (j (x (1/2)) - j (x 0)) := by
    linarith only [hl,congrArg (fun r : ℝ ↦ σ * r) hmean]
  have h₀ : |j (x 0) - p| < ε/16 := (hs _ (left_mem_Icc.mpr hhalf.le)).1.2.2
  have h₁ : |j (x (1/2)) - p| < ε/16 := (hs _ (right_mem_Icc.mpr hhalf.le)).1.2.2
  rcases hσ with rfl|rfl <;> linarith [abs_lt.mp h₀,abs_lt.mp h₁]

/-- Lemma 4.4 (lem:polar-type, it:polar-gradient). Completeness
excludes the two signed tests simultaneously. -/
theorem small_entry (ha : A ∈ C.polarFamily) (ho : IsOpen A)
    (hb : Bornology.IsBounded (j '' A)) (hd : C.S.DefScalar A j)
    (hc : ContDiffOn ℝ 1 j A) (he : ‖e‖ = 1) (hε : 0 < ε) :
    ∃ V ∈ C.polarFamily, ∀ z ∈ V, z ∈ A → |z (Fin.last C.m) * D j e z| ≤ ε := by
  have hh (σ : ℝ) (hσ : σ = -1 ∨ σ = 1) :=
    ((complete C).choice {z ∈ A | ε ≤ z (Fin.last C.m) * (σ * D j e z)}
      (fun _ hz ↦ ha.1 hz.1) (large_def C ho hd hc e σ ε)).resolve_left
      (no_large C ha ho hb hd hc he hσ hε)
  refine ⟨_,(complete C).inter_mem (hh (-1) (.inl rfl)) (hh 1 (.inr rfl)),?_⟩
  rintro z ⟨⟨_,h₁⟩,_,h₂⟩ hz
  have hl := lt_of_not_ge (fun h ↦ h₁ ⟨hz,h⟩ : ¬ε ≤ z (Fin.last C.m) * (-1 * D j e z))
  have hu := lt_of_not_ge (fun h ↦ h₂ ⟨hz,h⟩ : ¬ε ≤ z (Fin.last C.m) * (1 * D j e z))
  exact abs_le.mpr (by constructor <;> linarith)

#print axioms no_large
#print axioms small_entry

end DefinableGradient.Excursions.PolarTests
