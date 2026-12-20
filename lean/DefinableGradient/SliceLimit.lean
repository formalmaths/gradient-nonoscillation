module

public import DefinableGradient.GraphCoordinates
public import DefinableGradient.ObservationLimit
import Mathlib.Tactic.FieldSimp

/-! # The two normalized components in Lemma 2.44 -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped NNReal
namespace DefinableGradient
open Time Formula Minimum OMinimal
namespace SliceLimit
variable {S : OMinimal} {J : Set ℝ} {𝓓 : Set (Set ℝ)} {n j : ℕ}

/-- Definition 2.17 (def:late), the ambient filter induced by a time filter. -/
def along (ht : IsTimeFilter J 𝓓) : Filter ℝ where
  sets := {A | J ∩ A ∈ 𝓓}
  univ_sets := by simpa using ht.self_mem
  sets_of_superset := fun h hs ↦ ht.upward h (inter_subset_inter_right J hs) inter_subset_left
  inter_sets := by
    intro A B ha hb
    change J ∩ (A ∩ B) ∈ 𝓓
    exact ht.upward (ht.inter ha hb) (fun _ h ↦ ⟨h.1.1, h.1.2, h.2.2⟩) inter_subset_left

theorem late (ht : IsTimeFilter J 𝓓) {D : Set ℝ} (hd : D ∈ 𝓓) :
    ∀ᶠ t in along ht, t ∈ D :=
  ht.upward (E := J ∩ D) hd (fun _ h ↦ ⟨ht.domain hd h, h⟩) inter_subset_left

theorem limit {α : Type*} [NormedAddCommGroup α] {f : ℝ → α} {a : α} {D : Set ℝ}
    (ht : IsTimeFilter J 𝓓) (h : HasLimit 𝓓 D f a) : Tendsto f (along ht) (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [late ht (h ε hε)] with t hh
  rw [dist_eq_norm]
  exact hh.2

/-- Lemma 2.44 (lem:minimal-graph). Every convergent rescaling by an
eventually positive scalar has limit zero in the absence of direction. -/
theorem must_zero (ht : IsTimeFilter J 𝓓) {w : ℝ → Point n} (hn : NoLimitingDirection 𝓓 J w)
    {v : Point n} {r : ℝ → ℝ} (hp : ∀ᶠ t in along ht, 0 < r t)
    (hl : Tendsto (fun t ↦ (r t)⁻¹ • w t) (along ht) (𝓝 v)) : v = 0 := by
  by_contra hv
  let D := {t ∈ J | 0 < r t}
  have hd : D ∈ 𝓓 := hp
  apply hn
  apply direction_scale n v hv J 𝓓 ht D hd w r (fun _ h ↦ h.2)
  intro ε hε
  have he : ∀ᶠ t in along ht, dist ((r t)⁻¹ • w t) v < ε :=
    Metric.tendsto_nhds.mp hl _ hε
  refine ht.upward (ht.inter hd (show {t ∈ J | dist ((r t)⁻¹ • w t) v < ε} ∈ 𝓓 from he)) ?_
    (fun _ h ↦ h.1.1.1)
  intro t h
  exact ⟨⟨h.1, h.1.2.ne'⟩, by simpa only [dist_eq_norm, quotientValue] using h.2.2⟩

/-- The first component and the remaining coordinates are contractions. -/
theorem continuous_last : Continuous (last 1 n) := by
  apply (LipschitzWith.of_dist_le_mul (K := 1) (f := last 1 n) ?_).continuous
  intro x y
  simp only [dist_eq_norm, NNReal.coe_one, one_mul]
  have he := Fourth.norm_cat (fstCoord 1 n x - fstCoord 1 n y) (last 1 n x - last 1 n y)
  rw [← Fourth.cat_sub, split_coords, split_coords] at he
  exact le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq he.symm) (norm_nonneg _)

/-- Lemma 2.44 (lem:minimal-graph), write the limiting unit vector as (a,v). -/
theorem components (ht : IsTimeFilter J 𝓓) {e : ℝ → Point 1} {z : ℝ → Point n}
    (hl : HasLimitingDirection 𝓓 J (fun t ↦ concatenate (e t) (z t))) :
    let r := fun t ↦ ‖concatenate (e t) (z t)‖
    ∃ (a : ℝ) (v : Point n), a ^ 2 + ‖v‖ ^ 2 = 1 ∧ (∀ᶠ t in along ht, 0 < r t) ∧
      Tendsto (fun t ↦ (r t)⁻¹ * e t 0) (along ht) (𝓝 a) ∧
      Tendsto (fun t ↦ (r t)⁻¹ • z t) (along ht) (𝓝 v) := by
  intro r
  obtain ⟨u, hu, h⟩ := hl
  let W := fun t ↦ concatenate (e t) (z t)
  have hw : ∀ᶠ t in along ht, W t ≠ 0 := by
    obtain ⟨D, hd, _, hd'⟩ := h 1 one_pos
    filter_upwards [late ht hd] with t htd
    exact (hd' _ htd).1
  have hlim : Tendsto (fun t ↦ (r t)⁻¹ • W t) (along ht) (𝓝 u) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨D, hd, _, hd'⟩ := h ε hε
    filter_upwards [late ht hd] with t htd
    obtain ⟨hne, he⟩ := hd' _ htd
    rw [unitMap_of_ne hne] at he
    rwa [dist_eq_norm]
  let i := (0 : Fin 1).castAdd n
  refine ⟨u i, last 1 n u, ?_, hw.mono (fun t h' ↦ norm_pos_iff.mpr h'), ?_, ?_⟩
  · have he := Fourth.norm_cat (fstCoord 1 n u) (last 1 n u)
    rw [split_coords, hu, one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
      Real.norm_eq_abs, sq_abs] at he
    exact he.symm
  · have ht' := ((PiLp.continuous_apply 2 _ i).tendsto u).comp hlim
    simpa only [Function.comp_def, W, i, concatenate, ofLp_toLp, PiLp.smul_apply,
      Fin.append_left, smul_eq_mul] using ht'
  · have ht' := (continuous_last.tendsto u).comp hlim
    have he (t : ℝ) : last 1 n ((r t)⁻¹ • W t) = (r t)⁻¹ • z t := by
      change (r t)⁻¹ • last 1 n (concatenate (e t) (z t)) = _
      rw [last_concat]
    simpa only [Function.comp_def, he] using ht'

#print axioms components
#print axioms must_zero
end SliceLimit
end DefinableGradient
