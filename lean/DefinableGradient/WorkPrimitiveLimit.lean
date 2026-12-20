module

public import DefinableGradient.WorkPrimitiveComplete

/-! # The nondecreasing continuous uniform limit -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkPrimitive
open Matrix OMinimal Formula Minimum NormalChart

variable {S : OMinimal} {m : ℕ+} {U V : Set (Point m)} {T : Set (Set (Point m))}
  {M : ℝ} {f D : Point m × ℝ → ℝ}

/-- Lemma 3.29(iii) (lem:work-primitive, eq:kernel-limit).
Pass the order and range bounds to the limit. Record the same uniform
convergence both as the supremum in Definition 3.4 and pointwise on E. -/
theorem limit (hM : 1 ≤ M) (hT : CompleteOpenFamily S U T) (hv : V ∈ T)
    (ho : IsOpen V) (hf : Density S V M f)
    (hD : ∀ y ∈ V, ∀ t ∈ Icc 0 1, D (y, t) = primitive f y t) :
    ∃ d : ℝ → ℝ, MonotoneOn d (Icc 0 1) ∧ ContinuousOn d (Icc 0 1) ∧
      MapsTo d (Icc 0 1) (Icc 0 M) ∧ Uniform T V (Function.curry D) d ∧
      ∀ ε : ℝ, 0 < ε → ∃ E ∈ T, E ⊆ V ∧
        ∀ y ∈ E, ∀ s ∈ Icc (0 : ℝ) 1, |D (y,s) - d s| ≤ ε := by
  obtain ⟨d,hc,hd⟩ := complete hT hv (continuous hM hf hD) (cauchy hM hT hv ho hf hD)
  have h0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hp (ε : ℝ) (hε : 0 < ε) : ∃ y ∈ V, ∀ s ∈ Icc 0 1, |D (y,s) - d s| ≤ ε := by
    obtain ⟨E,he,hs,hh⟩ := hd ε hε
    obtain ⟨y,hy⟩ := hT.member_nonempty he
    exact ⟨y,hs hy,hh y hy⟩
  have hb (y) (hy : y ∈ V) (t) (ht : t ∈ Icc (0 : ℝ) 1) : D (y,t) ∈ Icc 0 M := by
    have h := increments hf hD y hy 0 h0 t ht ht.1
    rw [hD y hy 0 h0,primitive,intervalIntegral.integral_same,sub_zero,sub_zero] at h
    exact ⟨h.1,h.2.trans (mul_le_of_le_one_right (zero_le_one.trans hM) ht.2)⟩
  refine ⟨d,?_,hc,?_,?_,hd⟩
  · intro s hs t ht hst
    by_contra! h
    obtain ⟨y,hy,hh⟩ := hp _ (show 0 < (d s - d t)/3 by linarith)
    linarith [abs_le.mp (hh s hs),abs_le.mp (hh t ht),(increments hf hD y hy s hs t ht hst).1]
  · intro s hs
    constructor
    · by_contra! h
      obtain ⟨y,hy,hh⟩ := hp _ (show 0 < -d s/2 by linarith)
      linarith [(hb y hy s hs).1,abs_le.mp (hh s hs)]
    · by_contra! h
      obtain ⟨y,hy,hh⟩ := hp _ (show 0 < (d s - M)/2 by linarith)
      linarith [(hb y hy s hs).2,abs_le.mp (hh s hs)]
  · intro ε hε
    obtain ⟨E,he,_,hh⟩ := hd ε hε
    refine ⟨E,he,?_⟩
    intro y _ hy
    let A := (fun s ↦ |D (y,s) - d s|) '' Icc 0 1
    have hu : ε ∈ upperBounds A := by
      rintro _ ⟨s,hs,rfl⟩
      exact hh y hy s hs
    have hn : 0 ≤ sSup A :=
      (abs_nonneg _).trans (le_csSup ⟨ε,hu⟩ (mem_image_of_mem _ h0))
    change ‖sSup A‖ ≤ ε * 1
    rw [Real.norm_of_nonneg hn,mul_one]
    exact csSup_le ⟨_,mem_image_of_mem _ h0⟩ (fun _ h ↦ hu h)

#print axioms limit

end DefinableGradient.Levels.WorkPrimitive
