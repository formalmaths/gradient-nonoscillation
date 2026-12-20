module

public import DefinableGradient.SliceLimit

/-! # Wall avoidance and clearance from scalar graph tests in Lemma 2.44 -/

@[expose] public section
noncomputable section
open Set Filter
open scoped NNReal

namespace DefinableGradient
open Time Formula OMinimal

/-- Lemma 2.44 (eq:graph-wall-visits), use Lemma 2.29(iii) for two ordered visits. -/
theorem wall_visits_of_maximal {d : ℕ+} {J : Set ℝ} {𝓓 : Set (Set ℝ)}
    {x : ℝ → Point d} {A : Set (Point d)} (h : MaximalTimeFilter (d := d) J 𝓓 x A) :
    WallVisits J 𝓓 := by
  intro D hd G hg hn hn'
  let E (i : Fin 2) := if i = 0 then G else J \ G
  have hs (i : Fin 2) : E i ⊆ J := by
    unfold E
    split
    · exact hg
    · exact sdiff_subset
  have hr (i : Fin 2) : Recurrent J 𝓓 (E i) := by
    unfold Recurrent E
    split
    · exact hn'
    · rwa [sdiff_sdiff_cancel_left hg]
  obtain ⟨I, ⟨a, _, b, _, _, rfl⟩, hi, t, ht, hm⟩ :=
    ordered_visits h hd (by decide : 0 < 2) E hs hr
  exact ⟨_, hi (ht 0).1, _, hi (ht 1).1, hm (by decide : (0 : Fin 2) < 1),
    (Icc_subset_Icc (ht 0).1.1 (ht 1).1.2).trans hi, (ht 0).2, (ht 1).2⟩

namespace WallGraph
variable {S : OMinimal} {j : ℕ}

/-- Lemma 2.44 (eq:graph-wall-cover), the integer dimension of a wall in
dimension j+1 is at most j. -/
theorem dim_le {H : Set (Point (j + 1))} (hh : IsWall S H) :
    dimension H ≤ (j : EReal) := by
  apply sSup_le
  rintro _ ⟨k, i, rfl, hi⟩
  have he : (k : EReal) ≤ dimension H := by
    apply le_sSup
    exact ⟨k, i, rfl, hi⟩
  have hl : (k : EReal) < ((j + 1 : ℕ) : EReal) := he.trans_lt hh.2.2.2
  have hkj : k < j + 1 := by exact_mod_cast hl
  exact_mod_cast (Nat.le_of_lt_succ hkj)

/-- Lemma 2.44 (eq:graph-wall-cover), a positive finite family of rotated
scalar graphs covering the wall. -/
theorem cover (hcover : GraphCoverStatement) {H : Set (Point (j + 1))} (hh : IsWall S H) :
    ∃ (p : ℕ+) (U : Fin p → Point (j + 1) ≃ₗᵢ[ℝ] Point (j + 1))
      (η : Fin p → Point j → Point 1),
      (∀ i, S.DefMap univ (η i) ∧ ∃ L, LipschitzWith L (η i)) ∧
      ∀ z ∈ H, ∃ i u, SplitCoords (U i z) u (η i u) := by
  have hc := hcover S ⟨j + 1, Nat.succ_pos _⟩ j H hh.2.2.1 (dim_le hh) (Nat.lt_succ_self j)
  change ∃ (p : ℕ+) (U : Fin p → Point (j + 1) ≃ₗᵢ[ℝ] Point (j + 1))
      (η : Fin p → Point j → Point (j + 1 - j)),
      (∀ i, S.DefMap univ (η i) ∧ ∃ L, LipschitzWith L (η i)) ∧
      ∀ z ∈ H, ∃ i u, SplitCoords (U i z) u (η i u) at hc
  rwa [show j + 1 - j = 1 by omega] at hc

/-- Lemma 2.44 (eq:graph-sign), the graph coordinate is the vertical displacement. -/
theorem offset {z : Point (j + 1)} {u : Point j} {v : Point 1}
    (hz : SplitCoords z u v) (η : Point j → Point 1) :
    last j 1 z - η (fstCoord j 1 z) = v - η u := by
  have he : z = concatenate u v := PiLp.ext fun i ↦ hz.2 i i rfl
  rw [he, fstCoord_concat, last_concat]

/-- Lemma 2.44 (eq:graph-clear), a Lipschitz bound for a component of one
graph displacement relative to any point on that graph. -/
theorem estimate (U : Point (j + 1) ≃ₗᵢ[ℝ] Point (j + 1)) {η : Point j → Point 1}
    {L : ℝ≥0} (hl : LipschitzWith L η) (b : Point (j + 1))
    {z : Point (j + 1)} {u : Point j} (hz : SplitCoords (U z) u (η u)) :
    |(last j 1 (U b) - η (fstCoord j 1 (U b))) 0| ≤ (1 + (L : ℝ)) * dist b z := by
  let Z := fun y ↦ last j 1 (U y) - η (fstCoord j 1 (U y))
  have hZ : ∀ y s v, SplitCoords (U y) s v → Z y = v - η s :=
    fun _ _ _ h ↦ offset h η
  have hd := LowerGraph.displacement_lip (q := 1) U hl hZ b z
  change ‖Z b - Z z‖ ≤ (1 + (L : ℝ)) * ‖b - z‖ at hd
  rw [hZ _ _ _ hz, sub_self, sub_zero, ← dist_eq_norm] at hd
  have he := PiLp.norm_apply_le (Z b) 0
  rw [Real.norm_eq_abs] at he
  exact he.trans hd

#print axioms dim_le
#print axioms cover
#print axioms offset
#print axioms estimate
end WallGraph
#print axioms wall_visits_of_maximal


/-- Lemma 2.44 (eq:graph-wall-cover, eq:graph-sign), avoiding every scalar
graph in the finite covering eventually avoids the entire wall. -/
theorem wall_avoid {S : OMinimal} {j : ℕ} {J : Set ℝ} {𝓓 : Set (Set ℝ)}
    (ht : IsTimeFilter J 𝓓) (hcover : GraphCoverStatement) {b : ℝ → Point (j + 1)}
    (hne : ∀ (U : Point (j + 1) ≃ₗᵢ[ℝ] Point (j + 1)) (η : Point j → Point 1),
      S.DefMap univ η → (∃ L, LipschitzWith L η) → ∀ᶠ t in SliceLimit.along ht,
        (last j 1 (U (b t)) - η (fstCoord j 1 (U (b t)))) 0 ≠ 0) :
    ∀ H, IsWall S H → J \ b ⁻¹' H ∈ 𝓓 := by
  intro H hh
  obtain ⟨p, U, η, hη, hcov⟩ := WallGraph.cover hcover hh
  have he : ∀ᶠ t in SliceLimit.along ht, ∀ i : Fin p,
      (last j 1 (U i (b t)) - η i (fstCoord j 1 (U i (b t)))) 0 ≠ 0 :=
    eventually_all.mpr fun i ↦ hne (U i) (η i) (hη i).1 (hη i).2
  change ∀ᶠ t in SliceLimit.along ht, b t ∉ H
  filter_upwards [he] with t h
  intro hb
  obtain ⟨i, u, hz⟩ := hcov _ hb
  apply h i
  rw [WallGraph.offset hz (η i), sub_self]
  rfl

/-- Lemma 2.44 (eq:graph-clear), minimize the absolute displacements in a finite
cover. A common Lipschitz bound controls that minimum by the distance to the wall. -/
theorem wall_estimate {S : OMinimal} {j n : ℕ} {J : Set ℝ} {𝓓 : Set (Set ℝ)}
    (ht : IsTimeFilter J 𝓓) (hcover : GraphCoverStatement) {b : ℝ → Point (j + 1)}
    {w : ℝ → Point n}
    (hsmall : ∀ (U : Point (j + 1) ≃ₗᵢ[ℝ] Point (j + 1)) (η : Point j → Point 1),
      S.DefMap univ η → (∃ L, LipschitzWith L η) → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t in SliceLimit.along ht,
        ‖w t‖ < ε * |(last j 1 (U (b t)) - η (fstCoord j 1 (U (b t)))) 0|) :
    Clearance S 𝓓 J b (fun t ↦ ‖w t‖) := by
  intro H hh ε hε
  obtain ⟨p, U, η, hη, hcov⟩ := WallGraph.cover hcover hh
  choose L hL using fun i ↦ (hη i).2
  let K := max 1 (Finset.univ.sup L)
  have hK : (1 : ℝ≥0) ≤ K := le_max_left _ _
  have hLK (i : Fin p) : L i ≤ K :=
    (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)
  have hpos : 0 < 1 + (K : ℝ) :=
    add_pos zero_lt_one (zero_lt_one.trans_le (by exact_mod_cast hK))
  let e := fun (t : ℝ) (i : Fin p) ↦
    |(last j 1 (U i (b t)) - η i (fstCoord j 1 (U i (b t)))) 0|
  have he : ∀ᶠ t in SliceLimit.along ht, ∀ i : Fin p, ‖w t‖ < ε / (1 + K) * e t i :=
    eventually_all.mpr fun i ↦ hsmall (U i) (η i) (hη i).1 (hη i).2 _ (div_pos hε hpos)
  change ∀ᶠ t in SliceLimit.along ht, ‖w t‖ < ε * Metric.infDist (b t) H
  filter_upwards [he] with t h
  have hp : Nonempty (Fin p) := ⟨⟨0, p.pos⟩⟩
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ (e t) Finset.univ_nonempty
  have hbound : e t i / (1 + K) ≤ Metric.infDist (b t) H := by
    apply (Metric.le_infDist hh.1).mpr
    intro z hz
    obtain ⟨r, u, hsplit⟩ := hcov _ hz
    rw [div_le_iff₀ hpos, mul_comm]
    exact (hmin r (Finset.mem_univ r)).trans ((WallGraph.estimate _ (hL r) (b t) hsplit).trans
      (mul_le_mul_of_nonneg_right (add_le_add_right (show (L r : ℝ) ≤ K from hLK r) 1)
        dist_nonneg))
  have hfin := h i
  rw [div_mul_eq_mul_div, mul_div_assoc] at hfin
  exact hfin.trans_le (mul_le_mul_of_nonneg_left hbound hε.le)

#print axioms wall_avoid
#print axioms wall_estimate

end DefinableGradient
