module

public import DefinableGradient.DecayAtEndpoint
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.Order.IntermediateValue

/-! # Heights of Lipschitz paths in Kurdyka–Parusiński Lemma 1.1 -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped NNReal

namespace DefinableGradient.KP

/-- Lemma 2.37 (pre:cover), eq:graph-length, Kurdyka–Parusiński Lemma 1.1.
A height with relative differential bounded by C is CH-Lipschitz along
an H-Lipschitz base path. Propagate the estimate with constant (ε+C)H
on each time interval, then let ε decrease to zero. -/
theorem height_lipschitz {m : ℕ} {E : Set (Point m)} {f : Point m → ℝ}
    {α : ℝ → Point m} {C H : ℝ≥0}
    (hd : ∀ x ∈ E, ∃ D : Point m →L[ℝ] ℝ, HasFDerivWithinAt f D E x ∧ ‖D‖ ≤ C)
    (ha : MapsTo α (Icc (0 : ℝ) 1) E)
    (hl : LipschitzOnWith H α (Icc (0 : ℝ) 1)) :
    LipschitzOnWith (C * H) (f ∘ α) (Icc (0 : ℝ) 1) := by
  let I := Icc (0 : ℝ) 1
  let g := f ∘ α
  have hf : ContinuousOn f E := by
    intro x hx
    obtain ⟨D, hD, _⟩ := hd x hx
    exact hD.continuousWithinAt
  have hg : ContinuousOn g I := hf.comp hl.continuousOn ha
  have hlocal (ε : ℝ) (hε : 0 < ε) (t : ℝ) (ht : t ∈ I) :
      ∀ᶠ u in 𝓝[I] t, |g u - g t| ≤ (ε + C) * H * |u - t| := by
    obtain ⟨D, hD, hC⟩ := hd _ (ha ht)
    have hα := (hl.continuousOn t ht).tendsto_nhdsWithin ha
    filter_upwards [hα.eventually (hD.isLittleO.def hε), self_mem_nhdsWithin] with u hu hui
    have hdα := hl.dist_le_mul u hui t ht
    rw [dist_eq_norm, Real.dist_eq] at hdα
    rw [← Real.norm_eq_abs, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hdα (add_nonneg hε.le C.coe_nonneg))
    rw [add_mul]
    exact (norm_le_norm_sub_add _ (D (α u - α t))).trans
      (add_le_add hu ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))))
  have hpair (a b : ℝ) (ha' : a ∈ I) (hb' : b ∈ I) (hab : a ≤ b) :
      dist (g b) (g a) ≤ ↑(C * H) * dist b a := by
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab), NNReal.coe_mul]
    have hlim : Tendsto (fun ε : ℝ ↦ (ε + C) * H * (b - a)) (𝓝[>] 0)
        (𝓝 (↑C * ↑H * (b - a))) := by
      have hc : Continuous (fun ε : ℝ ↦ (ε + C) * H * (b - a)) :=
        ((continuous_id.add continuous_const).mul continuous_const).mul continuous_const
      simpa using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with ε hε
    let K := (ε + C) * H
    let A := {t : ℝ | |g t - g a| ≤ K * (t - a)}
    have hs : Icc a b ⊆ I := Icc_subset_Icc ha'.1 hb'.2
    have hclosed : IsClosed (A ∩ Icc a b) := by
      have h₁ : ContinuousOn (fun t ↦ |g t - g a|) (Icc a b) :=
        ((hg.mono hs).sub continuousOn_const).abs
      have h₂ : ContinuousOn (fun t ↦ K * (t - a)) (Icc a b) :=
        continuousOn_const.mul (continuousOn_id.sub continuousOn_const)
      rw [inter_comm]
      exact isClosed_Icc.isClosed_le h₁ h₂
    have hall : Icc a b ⊆ A := by
      apply hclosed.Icc_subset_of_forall_mem_nhdsWithin (by simp [A])
      rintro t ⟨ht, ht'⟩
      have hright : 𝓝[>] t ≤ 𝓝[I] t :=
        nhdsWithin_le_of_mem (mem_of_superset (Icc_mem_nhdsGT_of_mem ht') hs)
      have htI := hs (Ico_subset_Icc_self ht')
      filter_upwards [(hlocal ε hε t htI).filter_mono hright, self_mem_nhdsWithin] with u hu htu
      rw [abs_of_pos (sub_pos.mpr (show t < u from htu))] at hu
      calc
        _ ≤ |g u - g t| + |g t - g a| := abs_sub_le _ _ _
        _ ≤ K * (u - t) + K * (t - a) := add_le_add hu ht
        _ = K * (u - a) := by rw [← mul_add, sub_add_sub_cancel]
    exact hall (right_mem_Icc.mpr hab)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rcases le_total y x with h | h
  · exact hpair y x hy hx h
  · rw [dist_comm, dist_comm x]
    exact hpair x y hx hy h

#print axioms height_lipschitz

end DefinableGradient.KP
