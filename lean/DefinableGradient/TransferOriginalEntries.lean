module

public import DefinableGradient.TransferLimit
public import DefinableGradient.TransferBlock
public import DefinableGradient.FrameRead
public import DefinableGradient.FrameWeighted

/-! # Scalar observations of the entries of the normal block -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.NormalChart
open OMinimal Formula Minimum Time

variable {S : OMinimal} {m : ℕ} {k : ℕ+} {U : Set (Point m)}
    {J : Set ℝ} {𝓓 : Set (Set ℝ)} {b : ℝ → Point m} {H : ℝ}

/-- Lemma 2.47 (nri:s2:chart), apply Lemma 2.32 to each scalar entry
of L and collect the resulting real limits as the entries of A. -/
theorem matrix_entry_limits (ht : IsTimeFilter J 𝓓) (hu : S.DefSet U)
    (hU : J ∩ b ⁻¹' U ∈ 𝓓) (hb : CompleteOpenType S J 𝓓 J b)
    (L : Point m → Mat k) (hL : S.DefMap U (fun u ↦ flatten (L u)))
    (hbound : ∀ u ∈ U, ‖L u‖ ≤ H) :
    ∃ A : Mat k, ∀ i j : Fin k, HasLimit 𝓓 (J ∩ b ⁻¹' U) (fun t ↦ L (b t) i j) (A i j) := by
  have hlim (i j : Fin k) : ∃ a : ℝ,
      HasLimit 𝓓 (J ∩ b ⁻¹' U) (fun t ↦ L (b t) i j) a := by
    let f := fun u ↦ L u i j
    have hd : S.DefScalar U f := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact RankAux.point_def _ _ _
      have hz := RankAux.coord_def hm (Nat.mul_pos k.pos k.pos) hL (finProdFinEquiv (i,j))
      simpa only [flatten,Equiv.symm_apply_apply] using hz
    have hnorm (v : Point 1) : ‖v‖ = |v 0| := by
      rw [← Real.norm_eq_abs, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    have hbd : Bornology.IsBounded ((singletonCoord ∘ f) '' U) := by
      apply (Metric.isBounded_closedBall (x := 0) (r := H)).subset
      rintro _ ⟨u,hu',rfl⟩
      rw [Metric.mem_closedBall,dist_zero_right,hnorm,← Real.norm_eq_abs]
      exact (Matrix.norm_apply_le_l2_opNorm (L u) i j).trans (hbound u hu')
    obtain ⟨a,ha⟩ : ∃ a : Point 1, HasLimit 𝓓 (J ∩ b ⁻¹' U) ((singletonCoord ∘ f) ∘ b) a :=
      observation_limit S m ⟨1,one_pos⟩ J 𝓓 ht b hb U hu hU (singletonCoord ∘ f) hbd hd
    refine ⟨a 0,fun ε hε ↦ ?_⟩
    exact ht.upward (ha ε hε) (fun t h ↦ ⟨h.1,
      (PiLp.norm_apply_le (singletonCoord (L (b t) i j) - a) 0).trans_lt h.2⟩) (fun _ h ↦ h.1.1)
  choose A hA using hlim
  exact ⟨A,hA⟩

/-- Lemma 2.47 (nri:s2:chart), the entrywise maximum on a positive
square matrix is taken over all ordered pairs of indices. -/
def largestEntry (A : Mat k) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : Fin k × Fin k ↦ |A p.1 p.2|)

/-- Lemma 2.47 (nri:s2:chart), the sharp k times maximum entry estimate
for the Euclidean operator norm, using the Cauchy–Schwarz bound through
the Frobenius norm. -/
theorem norm_le_largestEntry (A : Mat k) : ‖A‖ ≤ (k.val : ℝ) * largestEntry A := by
  have hb (i j : Fin k) : |A i j| ≤ largestEntry A :=
    Finset.le_sup' (fun p : Fin k × Fin k ↦ |A p.1 p.2|) (Finset.mem_univ (i,j))
  have hc := (abs_nonneg _).trans (hb 0 0)
  have hcol := FrameWeighted.column_bound (flatten A) hc (fun i ↦ hb _ _)
  have hf := FrameSmooth.read_frobenius (flatten A)
  have he : FrameSmooth.readMatrix k.val k.val (flatten A) = A := unflat_flatten A
  rw [he] at hf
  rw [Nat.cast_mul,Real.sqrt_mul_self (by positivity)] at hcol
  exact (Matrix.l2_opNorm_le_frobenius_norm A).trans (hf.le.trans hcol)

/-- Lemma 2.47 (nri:s2:chart), finite intersection of all scalar
accuracy tests forces the matrix discrepancy Δ to converge to zero. -/
theorem matrix_limit_from_entries (ht : IsTimeFilter J 𝓓) {D : Set ℝ} (hD : D ∈ 𝓓)
    {L : ℝ → Mat k} {A : Mat k}
    (h : ∀ i j, HasLimit 𝓓 D (fun t ↦ L t i j) (A i j)) : HasLimit 𝓓 D L A := by
  intro ε hε
  have hk : 0 < (k.val : ℝ) := Nat.cast_pos.mpr k.pos
  let d := ε / k.val
  have hd : 0 < d := div_pos hε hk
  obtain ⟨T,hT,hs,ha⟩ := ht.restrictFinite hD
    (fun p : Fin k × Fin k ↦ {t ∈ D | ‖L t p.1 p.2 - A p.1 p.2‖ < d})
    (fun p ↦ h p.1 p.2 d hd) Finset.univ
  refine ht.upward (E := {t ∈ D | ‖L t - A‖ < ε}) hT ?_
    (fun _ h ↦ ht.domain hD h.1)
  intro t hT'
  have he : largestEntry (L t - A) < d :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr (fun p _ ↦ (ha p (Finset.mem_univ _) hT').2)
  exact ⟨hs hT', (norm_le_largestEntry _).trans_lt ((mul_lt_mul_of_pos_left he hk).trans_eq
    (mul_div_cancel₀ ε hk.ne'))⟩

#print axioms matrix_entry_limits
#print axioms largestEntry
#print axioms norm_le_largestEntry
#print axioms matrix_limit_from_entries
end DefinableGradient.NormalChart
