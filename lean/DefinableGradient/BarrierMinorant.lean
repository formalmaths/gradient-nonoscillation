module

public import DefinableGradient.Extension
public import DefinableGradient.ScalarCylinders

/-! # The Lipschitz minorant of the angular cutoff -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Barrier
open OMinimal Formula Minimum

/-- Lemma 2.58 (nri:s2:barrier), the infimum in nri:s2:minorant. -/
def minorant {m : ℕ} (E : Set (Point m)) (κ : Point m → ℝ) (b : Point m) : ℝ :=
  sInf ((fun z ↦ κ z + dist b z) '' E) / 2

/-- Lemma 2.58 (nri:s2:barrier), exact bounds and Lipschitz constant
in nri:s2:minorant. Positivity uses continuity only relative to E. -/
theorem minorant_bounds {m : ℕ} {E : Set (Point m)} {κ : Point m → ℝ}
    (hc : ContinuousOn κ E) (hp : ∀ z ∈ E, 0 < κ z) :
    ∀ b ∈ E, 0 < minorant E κ b ∧ minorant E κ b ≤ κ b / 2 ∧
      ∀ c ∈ E, |minorant E κ b - minorant E κ c| ≤ dist b c / 2 := by
  intro b hb
  let F (x : Point m) := (fun z ↦ κ z + dist x z) '' E
  have hne (x) : (F x).Nonempty := ⟨_,b,hb,rfl⟩
  have hbd (x) : BddBelow (F x) := ⟨0,by
    rintro _ ⟨z,hz,rfl⟩
    exact add_nonneg (hp z hz).le dist_nonneg⟩
  have hub (x z) (hz : z ∈ E) : sInf (F x) ≤ κ z + dist x z :=
    csInf_le (hbd _) (mem_image_of_mem _ hz)
  have hdiff (x y : Point m) : sInf (F x) - dist x y ≤ sInf (F y) := by
    apply le_csInf (hne _)
    rintro _ ⟨z,hz,rfl⟩
    linarith [hub x z hz,dist_triangle x y z]
  obtain ⟨d,hd,hnear⟩ := Metric.continuousWithinAt_iff.mp (hc b hb) (κ b / 2) (by
    linarith [hp b hb])
  have hlo : min (κ b / 2) d ≤ sInf (F b) := by
    apply le_csInf (hne _)
    rintro _ ⟨z,hz,rfl⟩
    by_cases hs : dist z b < d
    · have hw := hnear hz hs
      rw [Real.dist_eq,abs_lt] at hw
      linarith [min_le_left (κ b / 2) d,dist_nonneg (x := b) (y := z)]
    · change min (κ b / 2) d ≤ κ z + dist b z
      rw [dist_comm b z]
      linarith [le_of_not_gt hs,min_le_right (κ b / 2) d,hp z hz]
  change 0 < sInf (F b) / 2 ∧ _ ∧ _
  refine ⟨div_pos ((lt_min (by linarith [hp b hb]) hd).trans_le hlo) two_pos,?_,?_⟩
  · simpa only [minorant,dist_self,add_zero] using div_le_div_of_nonneg_right (hub b b hb)
      two_pos.le
  · intro c _
    change |sInf (F b) / 2 - sInf (F c) / 2| ≤ dist b c / 2
    rw [abs_le]
    constructor <;> linarith [hdiff b c,hdiff c b,dist_comm b c]

/-- Lemma 2.58 (nri:s2:barrier). The graph of the minorant is definable
by the strict upper cuts of the same infimum used in nri:s2:minorant. -/
theorem minorant_def {S : OMinimal} {m : ℕ} {E : Set (Point m)} {κ : Point m → ℝ}
    (hE : S.DefSet E) (hκ : S.DefScalar E κ) (hp : ∀ z ∈ E, 0 < κ z) :
    S.DefScalar E (minorant E κ) := by
  rcases E.eq_empty_or_nonempty with rfl | he
  · apply scalar_of_test
    exact iff_test (Test.true_test S _).neg fun _ ↦ by simp
  let F (b : Point m) := (fun z ↦ κ z + dist b z) '' E
  have hbd (x) : BddBelow (F x) := ⟨0,by
    rintro _ ⟨z,hz,rfl⟩
    exact add_nonneg (hp z hz).le dist_nonneg⟩
  have hf : S.DefScalar univ (fun x ↦ sInf (F x)) := by
    apply Extension.cuts S one_pos
    intro i
    apply iff_test (Extension.sublevel S one_pos E (fun z ↦ singletonCoord (κ z)) hκ
      1 one_pos i)
    intro z
    change (∃ u ∈ E, κ u + 1 * dist (fstCoord m (1 + 1) z) u < _) ↔ sInf (F _) < _
    rw [csInf_lt_iff (hbd _) (he.image _)]
    simp [F]
  have hval := ScalarCounts.value_test (Nat.succ_pos _) hf (first m 1)
    ((Formula.const 2).mul (second m 1 0))
  have htest : Test S (fun z : Point (m + 1) ↦ fstCoord m 1 z ∈ E) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [he.eq_univ]
      exact Test.true_test S _
    · exact (first m 1).mem (Nat.succ_pos _) hm hE
  apply scalar_of_test
  apply iff_test (htest.conj hval)
  intro z
  change (_ ∧ _ ∧ 2 * _ = sInf (F _)) ↔ _ ∧ _ = sInf (F _) / 2
  constructor
  · rintro ⟨hz,_,h⟩
    exact ⟨hz,by linarith⟩
  · rintro ⟨hz,h⟩
    exact ⟨hz,mem_univ _,by linarith⟩

#print axioms minorant_bounds
#print axioms minorant_def
end DefinableGradient.Barrier
