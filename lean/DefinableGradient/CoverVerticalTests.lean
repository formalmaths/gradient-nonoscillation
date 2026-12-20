module

public import DefinableGradient.CoverVertical
public import DefinableGradient.CoverExceptional

/-! # Definability and finite fibers of a locally controlled projection -/

@[expose] public section
noncomputable section
open Set WithLp Filter Topology
namespace DefinableGradient.Cover
open Formula Minimum OMinimal

/-- Lemma 2.37 (pre:cover), express the local comparison using a positive
radius and polynomial inequalities in squared norms. -/
theorem local_vertical_iff {m : ℕ} {A : Set (Point (m + 1))} {K : ℝ} (hk : 0 ≤ K)
    (z : Point (m + 1)) :
    LocalVertical A K z ↔ ∃ r : ℝ, 0 < r ∧ ∀ w ∈ A, ‖w - z‖ ^ 2 < r ^ 2 →
      ‖w - z‖ ^ 2 ≤ K ^ 2 * ‖fstCoord m 1 (w - z)‖ ^ 2 := by
  unfold LocalVertical Filter.Eventually
  rw [Metric.mem_nhdsWithin_iff]
  apply exists_congr
  intro r
  apply and_congr_right
  intro hr
  have hd (w) : w ∈ Metric.ball z r ↔ ‖w - z‖ ^ 2 < r ^ 2 := by
    rw [Metric.mem_ball, dist_eq_norm, sq_lt_sq₀ (norm_nonneg _) hr.le]
  have he (w) : ‖w - z‖ ≤ K * ‖fstCoord m 1 (w - z)‖ ↔
      ‖w - z‖ ^ 2 ≤ K ^ 2 * ‖fstCoord m 1 (w - z)‖ ^ 2 := by
    rw [← mul_pow, sq_le_sq₀ (norm_nonneg _) (mul_nonneg hk (norm_nonneg _))]
  constructor
  · exact fun h w hw h' ↦ (he w).mp (h ⟨(hd w).mpr h',hw⟩)
  · exact fun h w hw ↦ (he w).mpr (h w hw.2 ((hd w).mp hw.1))

/-- Lemma 2.37 (pre:cover), the locus of local inverse estimates inside
a definable set is definable for every fixed nonnegative constant. -/
theorem local_vertical_def {m : ℕ} {S : OMinimal} {A : Set (Point (m + 1))}
    (hd : S.DefSet A) {K : ℝ} (hk : 0 ≤ K) : S.DefSet {z ∈ A | LocalVertical A K z} := by
  apply Test.conj (show Test S (fun z ↦ z ∈ A) from hd)
  apply iff_test _ (fun z ↦ (local_vertical_iff hk z).symm)
  apply exists_real (Nat.succ_pos m)
  have hr := second (m + 1) 1 0
  apply Test.conj ((Formula.const 0).lt hr S)
  apply all_points (Nat.succ_pos _) (Nat.succ_pos m)
  have hw := second (m + 1 + 1) (m + 1)
  have ht := hw.sub ((first (m + 1) 1).lift (m + 1))
  have hπ : Tuple (fun z ↦ fstCoord m 1
      (last (m + 1 + 1) (m + 1) z - fstCoord (m + 1) 1 (fstCoord (m + 1 + 1) (m + 1) z))) :=
    fun i ↦ ht (i.castAdd 1)
  exact both (hw.mem (Nat.add_pos_right _ (Nat.succ_pos _)) (Nat.succ_pos _) hd)
    (both (ht.sq.lt (hr.lift (m + 1)).sq S)
      (ht.sq.le ((Formula.const (K ^ 2)).mul hπ.sq) S))

#print axioms local_vertical_iff
#print axioms local_vertical_def

/-- Lemma 2.37 (pre:cover), coincident base coordinates force equality
locally, so every point in a scalar fiber is isolated. -/
theorem local_vertical_isolated {m : ℕ} {A : Set (Point (m + 1))} {K : ℝ}
    {x : Point m} {t : ℝ} (hv : LocalVertical A K (concatenate x (singletonCoord t))) :
    ∀ᶠ s in 𝓝 t, concatenate x (singletonCoord s) ∈ A → s = t := by
  let G := fun s ↦ concatenate x (singletonCoord s)
  have hc : Continuous G :=
    (splitHomeo m).continuous.comp (continuous_const.prodMk continuous_id)
  have ht := hc.tendsto t
  have he := ht.eventually (eventually_nhdsWithin_iff.mp hv)
  filter_upwards [he] with s hs
  intro ha
  have h := hs ha
  have hπ : fstCoord m 1 (G s - G t) = 0 := by
    change fstCoord m 1 (G s) - fstCoord m 1 (G t) = 0
    simp only [G, fstCoord_concat, sub_self]
  rw [hπ, norm_zero, mul_zero] at h
  have hst := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  have h' := congrArg (last m 1) hst
  simp only [G, last_concat] at h'
  exact congrArg (fun w : Point 1 ↦ w 0) h'

/-- Lemma 2.37 (pre:cover), a vertical fiber cannot contain an open
interval and is therefore finite by o-minimality. -/
theorem local_vertical_finite {m : ℕ} {S : OMinimal} {A : Set (Point (m + 1))}
    (hd : S.DefSet A) {K : ℝ} (hv : ∀ z ∈ A, LocalVertical A K z) (x : Point m) :
    {t : ℝ | concatenate x (singletonCoord t) ∈ A}.Finite := by
  apply finite_off_thick hd
  rintro ⟨a,b,hab,h⟩
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr hab
  have hi := local_vertical_isolated (hv _ (h t ht))
  have he : ∀ᶠ s in 𝓝 t, s = t := by
    filter_upwards [hi, isOpen_Ioo.mem_nhds ht] with s hs hs' using hs (h s hs')
  have he' := he.filter_mono (nhdsWithin_le_nhds (s := Ioi t))
  obtain ⟨s, heq, hgt⟩ := (he'.and self_mem_nhdsWithin).exists
  exact (ne_of_gt (show t < s from hgt)) heq

#print axioms local_vertical_isolated
#print axioms local_vertical_finite

end DefinableGradient.Cover

