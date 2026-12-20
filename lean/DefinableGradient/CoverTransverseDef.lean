module

public import DefinableGradient.CoverDirection

/-! # Definability of the quantitative transversality locus -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Cover
open Formula Minimum OMinimal

/-- Lemma 2.37 (pre:cover). A single radius works for all scalar multiples
of the direction. Squaring both sides expresses the test polynomially. -/
theorem transverse_iff {n : ℕ} {A : Set (Point n)} {v : Point n} {K : ℝ}
    (hk : 0 ≤ K) (z : Point n) :
    Transverse A v K z ↔ ∃ r : ℝ, 0 < r ∧ ∀ w ∈ A, ‖w - z‖ ^ 2 < r ^ 2 →
      ∀ s : ℝ, s ^ 2 ≤ K ^ 2 * ‖w - z - s • v‖ ^ 2 := by
  unfold Transverse Filter.Eventually
  rw [Metric.mem_nhdsWithin_iff]
  apply exists_congr
  intro r
  apply and_congr_right
  intro hr
  have hd (w) : w ∈ Metric.ball z r ↔ ‖w - z‖ ^ 2 < r ^ 2 := by
    rw [Metric.mem_ball, dist_eq_norm, sq_lt_sq₀ (norm_nonneg _) hr.le]
  have he (w : Point n) (s : ℝ) : |s| ≤ K * ‖w - z - s • v‖ ↔
      s ^ 2 ≤ K ^ 2 * ‖w - z - s • v‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs s, sq_le_sq₀ (abs_nonneg _) (mul_nonneg hk (norm_nonneg _))]
  constructor
  · exact fun h w hw h' s ↦ (he w s).mp (h ⟨(hd w).mpr h',hw⟩ s)
  · exact fun h w hw s ↦ (he w s).mpr (h w hw.2 ((hd w).mp hw.1) s)

#print axioms transverse_iff

/-- Lemma 2.37 (pre:cover). The quantitative transversality locus in a
definable set is definable for any fixed direction and nonnegative constant. -/
theorem transverse_def {S : OMinimal} {n : ℕ} (hn : 0 < n) {A : Set (Point n)}
    (hd : S.DefSet A) (v : Point n) {K : ℝ} (hk : 0 ≤ K) :
    S.DefSet {z ∈ A | Transverse A v K z} := by
  apply Test.conj (show Test S (fun z ↦ z ∈ A) from hd)
  apply iff_test _ (fun z ↦ (transverse_iff hk z).symm)
  apply exists_real hn
  have hr := second n 1 0
  apply Test.conj ((Formula.const 0).lt hr S)
  apply all_points (Nat.succ_pos _) hn
  have hw := second (n + 1) n
  have ht := hw.sub ((first n 1).lift n)
  apply both (hw.mem (Nat.add_pos_right _ hn) hn hd)
  apply both (ht.sq.lt (hr.lift n).sq S)
  apply all_reals (Nat.add_pos_right _ hn)
  have hs := second (n + 1 + n) 1 0
  have hv : Tuple (fun z ↦ last (n + 1 + n) 1 z 0 • v) :=
    fun i ↦ hs.mul (Formula.const (v i))
  exact hs.sq.le ((Formula.const (K ^ 2)).mul ((ht.lift 1).sub hv).sq) S

#print axioms transverse_def

end DefinableGradient.Cover
