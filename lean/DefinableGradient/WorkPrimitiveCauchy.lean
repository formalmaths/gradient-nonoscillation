module

public import DefinableGradient.WorkPrimitiveSamples
public import Mathlib.Topology.ContinuousMap.Compact

/-! # Uniform Cauchy estimate obtained from the mesh -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkPrimitive
open Matrix OMinimal Formula Minimum NormalChart

variable {S : OMinimal} {m : ℕ+} {U V : Set (Point m)} {T : Set (Set (Point m))}
  {M : ℝ} {f D : Point m × ℝ → ℝ}

/-- Lemma 3.29 (lem:work-primitive, eq:kernel-mesh), the sum of n
length bounds 1/n is one, uniformly in the truncation point s. -/
theorem mesh_close {y z : Point m} {n : ℕ+} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ i < n.val, |f (y, mid n i) - f (z, mid n i)| ≤ δ) (s : ℝ) :
    |mesh f n y s - mesh f n z s| ≤ δ := by
  have hn : (0 : ℝ) < n.val := by exact_mod_cast n.pos
  rw [mesh,mesh,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range n.val, δ * (n.val : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro k hk
      have hi := Finset.mem_range.mp hk
      rw [← sub_mul,abs_mul,abs_of_nonneg (le_max_left (0 : ℝ) _)]
      apply mul_le_mul (h _ hi) _ (le_max_left _ _) hδ.le
      exact max_le (by positivity)
        ((sub_le_sub (min_le_right _ _) le_rfl).trans_eq (midpoint n hi).2.2.2)
    _ = δ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; field_simp

/-- Lemma 3.29 (lem:work-primitive, eq:kernel-approx, eq:kernel-limit).
Choose n before taking the common restriction for its midpoint samples.
This is the Cauchy assertion in the uniform norm. -/
theorem cauchy (hM : 1 ≤ M) (hT : CompleteOpenFamily S U T) (hv : V ∈ T)
    (ho : IsOpen V) (hf : Density S V M f)
    (hD : ∀ y ∈ V, ∀ t ∈ Icc 0 1, D (y, t) = primitive f y t)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ E ∈ T, E ⊆ V ∧ ∀ y ∈ E, ∀ z ∈ E, ∀ s ∈ Icc (0 : ℝ) 1, |D (y,s) - D (z,s)| ≤ ε := by
  obtain ⟨N,hN⟩ := variation hM ho hf
  let K := N.val * M
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hM)
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (K / (ε/3))
  have hk' : 0 < k := by exact_mod_cast (div_nonneg hK hδ.le).trans_lt hk
  let n : ℕ+ := ⟨k,hk'⟩
  have hn : (0 : ℝ) < n.val := by exact_mod_cast hk'
  have hsmall : K / n.val ≤ ε/3 :=
    (div_le_iff₀ hn).mpr ((div_lt_iff₀' hδ).mp hk).le
  obtain ⟨E,hE,hs,he⟩ := samples hT hv hf n hδ
  refine ⟨E,hE,hs,?_⟩
  intro y hy z hz s h
  have h1 := (approx hf hD (hs hy) (hN y (hs hy)).1 (hN y (hs hy)).2 n h).trans hsmall
  have h2 := (approx hf hD (hs hz) (hN z (hs hz)).1 (hN z (hs hz)).2 n h).trans hsmall
  have h3 := mesh_close (f := f) (n := n) hδ (he y hy z hz) s
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp h1,abs_le.mp h2,abs_le.mp h3])

#print axioms mesh_close
#print axioms cauchy

end DefinableGradient.Levels.WorkPrimitive
