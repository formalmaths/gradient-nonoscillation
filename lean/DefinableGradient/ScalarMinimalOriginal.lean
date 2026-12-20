module

public import DefinableGradient.ScalarMinimalRatio
public import DefinableGradient.MinimalGraph
import DefinableGradient.DimensionOriginal

/-! # Signed graph quotients in the minimal graph argument -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient
open Time Formula OMinimal Blocks

namespace SliceLimit
variable {S : OMinimal} {J : Set ℝ} {𝓓 : Set (Set ℝ)} {n j : ℕ} {d : ℕ+} {x : ℝ → Point d}

/-- Lemma 2.44 (lem:minimal-graph). Obtain eq:graph-lift and eq:graph-sign
for the rotated lower graph, followed by eq:graph-quotient over its complement. -/
theorem one_graph_original (ht : IsTimeFilter J 𝓓) (hd : d.val = j + 1 + n)
    (hlo : LowerDirections S d J x 𝓓 (j + 1)) (R : Point d ≃ₗᵢ[ℝ] Point d)
    {h : Point (j + 1) → Point n} {b : ℝ → Point (j + 1)} {w : ℝ → Point n}
    (hh : S.DefMap univ h) (hlip : ∃ L, LipschitzWith L h)
    (hcoord : ∀ t ∈ J, SplitCoords (R (x t)) (b t) (h (b t) + w t))
    (hn : NoLimitingDirection 𝓓 J w)
    (U : Point (j + 1) ≃ₗᵢ[ℝ] Point (j + 1)) (η : Point j → Point 1)
    (hη : S.DefMap univ η) (hL : ∃ L, LipschitzWith L η) :
    let e := fun t ↦ last j 1 (U (b t)) - η (fstCoord j 1 (U (b t)))
    (∀ᶠ t in along ht, e t 0 ≠ 0) ∧
      (0 < n → CompleteOpenType S J 𝓓 J b → ∀ ε : ℝ, 0 < ε →
       ∀ᶠ t in along ht, ‖w t‖ < ε * |e t 0|) := by
  intro e
  let u := fun z ↦ U.symm (concatenate (fstCoord j 1 (U z)) (η (fstCoord j 1 (U z))))
  let Δ := fun t ↦ h (b t) - h (u (b t))
  have hl := graph_lift_direction hd hlo R hh hlip hcoord U hη hL
  obtain ⟨L, hL'⟩ := hlip
  have hD (t : ℝ) : ‖Δ t‖ ≤ (L : ℝ) * |e t 0| := by
    have he : dist (b t) (u (b t)) = |e t 0| := slice_dist U η (b t)
    rw [← he, ← dist_eq_norm]
    exact hL'.dist_le_mul _ _
  let K : ℝ := max 1 (L : ℝ)
  have hK : 1 ≤ K := le_max_left _ _
  have hΔ t : ‖Δ t‖ ≤ K * |e t 0| :=
    (hD t).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  have hlift := lift_difference (w := w) K hΔ
  have hproj t : ‖Δ t‖ ≤ (1 + K) * |e t 0| := by
    have h := hlift t
    rw [Fourth.cat_sub,sub_zero,add_sub_cancel_left] at h
    apply le_trans _ h
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),Fourth.norm_cat]
    exact le_add_of_nonneg_left (sq_nonneg _)
  obtain ⟨a,v,hu,hr,ha,hv⟩ := components ht hl
  have had := first_ne ht hn (show 0 ≤ 1 + K by linarith) hproj hu hr ha hv
  have hs := signed_component ht had hr ha
  have hne : ∀ᶠ t in along ht, e t 0 ≠ 0 := hs.mono fun _ h ↦ right_ne_zero_of_mul h.ne'
  refine ⟨hne, ?_⟩
  intro hn' hb
  obtain ⟨c, hc⟩ := slice_quotient (n := ⟨n, hn'⟩) ht hb hh ⟨L, hL'⟩ U hη hne
  exact (signed_ratio ht hn had hr ha hv hc).2

#print axioms one_graph_original
end SliceLimit

/-- Lemma 2.44 (lem:minimal-graph). Use the signs to avoid walls, establish
complete open type, then deduce clearance from the signed quotients. -/
theorem minimum_wall_original (hcov : GraphCoverStatement)
    {S : OMinimal} {d : ℕ+} {l n : ℕ} (hd : d.val = l + n)
    {J : Set ℝ} {𝓓 : Set (Set ℝ)} {x : ℝ → Point d} {A : Set (Point d)}
    (hmax : MaximalTimeFilter (d := d) J 𝓓 x A)
    (hlo : LowerDirections S d J x 𝓓 l) (R : Point d ≃ₗᵢ[ℝ] Point d)
    {h : Point l → Point n} {b : ℝ → Point l} {w : ℝ → Point n}
    (hh : S.DefMap univ h) (hlip : ∃ L, LipschitzWith L h) (hc : ContinuousOn b J)
    (hcoord : ∀ t ∈ J, SplitCoords (R (x t)) (b t) (h (b t) + w t))
    (hn : NoLimitingDirection 𝓓 J w) :
    CompleteOpenType S J 𝓓 J b ∧ (0 < n → Clearance S 𝓓 J b (fun t ↦ ‖w t‖)) := by
  have ht := hmax.toIsTimeFilter
  have hv := wall_visits_of_maximal hmax
  cases l with
  | zero =>
    refine ⟨Boundary.avoidance_original S 0 J 𝓓 b ht hc hv ?_, ?_⟩
    · exact fun H hH ↦ (SliceLimit.no_wall H hH).elim
    · exact fun _ H hH ↦ (SliceLimit.no_wall H hH).elim
  | succ j =>
    have hs := SliceLimit.one_graph_original ht hd hlo R hh hlip hcoord hn
    have ha := wall_avoid (S := S) (b := b) ht hcov
      (fun U η hη hL ↦ (hs U η hη hL).1)
    have hb := Boundary.avoidance_original S _ J 𝓓 b ht hc hv ha
    exact ⟨hb, fun hp ↦ wall_estimate ht hcov (fun U η hη hL ↦ (hs U η hη hL).2 hp hb)⟩

/-- Lemma 2.44 (lem:minimal-graph). Source argument with its numbered
antecedents explicit, including the signed limit comparison. -/
theorem minimal_graph_from_original_steps (hlower : GraphLowerStatement)
    (hcov : GraphCoverStatement) (hcross : ScalarCrossingStatement) :
    MinimalGraphStatement := by
  intro S d J x Ω 𝓕 m k A 𝓓 f
  obtain ⟨l, hl, R, h, b, w, hh, hlip, hc, hw, hml, h0, hcoord, hn, hlo⟩ :=
    f.minimum hlower
  have he : d.val = l + (d.val - l) := (Nat.add_sub_of_le hl).symm
  obtain ⟨hb, hcl⟩ := minimum_wall_original hcov he f.maximal hlo R hh hlip hc hcoord hn
  obtain ⟨hz, hld⟩ := f.graph_nonzero hl R hh hcoord hb
  have hclear := hcl (Nat.sub_pos_of_lt hld)
  obtain ⟨_, _, _, _, _, _, hf⟩ := f.reference.1
  have h2 := hf.graph_codim_two hcross f.maximal.toIsTimeFilter f.target
    f.maximal.unbounded R hld hb (fun t ht ↦ ⟨_, hcoord t ht⟩)
  exact ⟨l, hl, R, h, b, w, hh, hlip, hc, hw, hml, h2, h0, hcoord, hb, hclear, hz, hn⟩

#print axioms minimum_wall_original
#print axioms minimal_graph_from_original_steps

end DefinableGradient
