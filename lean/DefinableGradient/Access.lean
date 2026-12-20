module
public import DefinableGradient.DistanceTests

/-! # Clearance of an accessed width -/

public section
noncomputable section
open Set
namespace DefinableGradient
open Time OMinimal

/-- Lemma 3.2 (lem:access), definability of the strict comparison with distance
to a closed nonempty definable set, as used in the final step. -/
theorem OMinimal.width_test {m : ℕ} {S : OMinimal} {U : Set (Point m)}
    {a : Point m → ℝ} (ha : S.DefScalar U a) (hpos : ∀ y ∈ U, 0 < a y)
    {W : Set (Point m)} (hW : IsWall S W) {ε : ℝ} (hε : 0 < ε) :
    S.DefSet {y ∈ U | a y < ε * Metric.infDist y W} := by
  let G := (fun x ↦ concatenate x (singletonCoord (a x))) '' U
  have hg : S.DefSet G := ha
  have last (x : Point m) :
      concatenate x (singletonCoord (a x)) (Fin.natAdd m (0 : Fin 1)) = a x :=
    Fin.append_right x.ofLp (singletonCoord (a x)).ofLp _
  have hn : ∀ z ∈ G, 0 ≤ z (Fin.natAdd m (0 : Fin 1)) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [last]
    exact (hpos _ hx).le
  have h := S.distance_test hg hW.2.2.1 ε hε hn
  convert S.project (n := m) (m := 1) h using 1
  ext y
  constructor
  · rintro ⟨hy, hlt⟩
    refine ⟨_, ⟨⟨y, hy, rfl⟩, ?_⟩, fstCoord_concat _ _⟩
    intro w hw
    rw [last, fstCoord_concat]
    exact hlt.trans_le (mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hw) hε.le)
  · rintro ⟨_, ⟨⟨x, hx, rfl⟩, hlt⟩, rfl⟩
    obtain ⟨w, hw, he⟩ := hW.2.1.exists_infDist_eq_dist hW.1 x
    rw [fstCoord_concat]
    refine ⟨hx, ?_⟩
    rw [he]
    simpa only [last, fstCoord_concat] using hlt w hw

/-- Lemma 3.2 (lem:access). -/
theorem accessed_width (S : OMinimal) (m : ℕ) (J : Set ℝ) (𝓓 : Set (Set ℝ))
    (hf : IsTimeFilter J 𝓓) (D : Set ℝ) (hD : D ∈ 𝓓)
    (U : Set (Point m)) (_hU : S.DefSet U) (B : ℝ → Point m) (hB : MapsTo B D U)
    (hb : CompleteOpenType S J 𝓓 D B) (ρ : ℝ → ℝ) (hρ : ∀ t ∈ D, 0 ≤ ρ t)
    (hc : Clearance S 𝓓 D B ρ) (hl : HasLimit 𝓓 D ρ 0)
    (a : Point m → ℝ) (ha : ∀ y ∈ U, 0 < a y) (had : S.DefScalar U a)
    (hacc : Access J 𝓓 D B ρ a) :
    1 ≤ m ∧ HasLimit 𝓓 D (a ∘ B) 0 ∧ Clearance S 𝓓 D B (a ∘ B) := by
  obtain ⟨l, h, hlp, _, _, hrec⟩ := hacc
  let E := {t ∈ D | l * a (B t) ≤ ρ t ∧ ρ t ≤ h * a (B t)}
  -- Transfer from the recurrent set to a late definable base test.
  have transfer (V : Set (Point m)) (hV : S.DefSet V) (H : Set ℝ) (hH : H ∈ 𝓓)
      (hsub : H ∩ E ⊆ B ⁻¹' V) : D ∩ B ⁻¹' V ∈ 𝓓 := by
    refine (hb V hV).1.resolve_right fun hneg ↦ hrec ?_
    refine hf.upward (hf.inter hH hneg) ?_ sdiff_subset
    intro t ht
    exact ⟨ht.2.1, fun htE ↦ ht.2.2 ⟨htE.1, hsub ⟨ht.1, htE⟩⟩⟩
  have ha0 : HasLimit 𝓓 D (a ∘ B) 0 := by
    intro ε hε
    let V := U ∩ (singletonCoord ∘ a) ⁻¹' Metric.ball (0 : Point 1) ε
    have hV : S.DefSet V := S.defSet_ball_preimage had _ _ hε
    have hball (x : Point m) : singletonCoord (a x) ∈ Metric.ball (0 : Point 1) ε ↔
        ‖a x - 0‖ < ε := by
      simp [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, singletonCoord,
        Real.sqrt_sq_eq_abs]
    have late := transfer V hV _ (hl (l * ε) (mul_pos hlp hε))
    have hlower : D ∩ B ⁻¹' V ∈ 𝓓 := by
      apply late
      intro t ht
      have htd := ht.2.1
      refine ⟨hB htd, (hball _).mpr ?_⟩
      rw [sub_zero, Real.norm_of_nonneg (ha _ (hB htd)).le]
      have hlt := ht.1.2
      rw [sub_zero, Real.norm_of_nonneg (hρ t htd)] at hlt
      exact lt_of_mul_lt_mul_left (ht.2.2.1.trans_lt hlt) hlp.le
    exact hf.upward hlower (fun t ht ↦ ⟨ht.1, (hball _).mp ht.2.2⟩)
      (fun _ ht ↦ hf.domain hD ht.1)
  refine ⟨?_, ha0, ?_⟩
  · by_contra! hm
    have hm0 : m = 0 := by omega
    subst m
    obtain ⟨t, ht⟩ := Set.ne_empty_iff_nonempty.mp
      (show D ≠ ∅ from fun he ↦ hf.proper (he ▸ hD))
    have hs := ha0 (a (B t)) (ha _ (hB ht))
    refine hf.proper (hf.upward hs ?_ (empty_subset J))
    rintro u ⟨hu, hlt⟩
    change ‖a (B u) - 0‖ < a (B t) at hlt
    rw [Subsingleton.elim (B u) (B t), sub_zero, Real.norm_of_nonneg (ha _ (hB ht)).le] at hlt
    exact hlt.false
  · intro W hW ε hε
    have late := transfer _ (OMinimal.width_test had ha hW hε)
      _ (hc W hW (l * ε) (mul_pos hlp hε))
    have ht : D ∩ B ⁻¹' {y ∈ U | a y < ε * Metric.infDist y W} ∈ 𝓓 := by
      apply late
      intro t hte
      refine ⟨hB hte.2.1, lt_of_mul_lt_mul_left ?_ hlp.le⟩
      rw [← mul_assoc]
      exact hte.2.2.1.trans_lt hte.1.2
    exact hf.upward ht (fun _ hte ↦ ⟨hte.1, hte.2.2⟩) (fun _ hte ↦ hf.domain hD hte.1)

#print axioms OMinimal.width_test
#print axioms accessed_width
end DefinableGradient
