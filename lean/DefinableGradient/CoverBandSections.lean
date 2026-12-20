module

public import DefinableGradient.CoverBandSegment
public import DefinableGradient.CoverWhitney
import Mathlib.Tactic.Ring

/-! # Passing uniform slope estimates to sets with convex vertical fibers -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Cover

variable {m : ℕ} {E : Set (Point m)} {D : Point m → Set ℝ}

/-- Lemma 2.37 (pre:cover). Two heights in one convex fiber can be
joined by the vertical segment without leaving the set. -/
theorem vertical_segment {x : Point m} (hx : x ∈ E) (hd : Convex ℝ (D x))
    {s t : ℝ} (hs : s ∈ D x) (ht : t ∈ D x) :
    segment ℝ (concatenate x (singletonCoord s)) (concatenate x (singletonCoord t)) ⊆
      {z : Point (m + 1) | ∃ y ∈ E, ∃ u ∈ D y, z = concatenate y (singletonCoord u)} := by
  rw [segment_subset_iff]
  intro a b ha hb hab
  refine ⟨x, hx, a • s + b • t, hd hs ht ha hb hab, ?_⟩
  ext i
  cases i using Fin.addCases with
  | left j =>
    simp only [PiLp.add_apply, PiLp.smul_apply, concatenate, ofLp_toLp, Fin.append_left]
    rw [← add_smul, hab, one_smul]
  | right j =>
    simp only [PiLp.add_apply, PiLp.smul_apply, concatenate, ofLp_toLp, Fin.append_right,
      singletonCoord]

/-- Lemma 2.37 (pre:cover), a sufficient uniform estimate for a cylinder
with convex fibers. Travel along a section, then along a vertical segment. -/
theorem whitney_sections (hw : Whitney E) (hd : ∀ x ∈ E, Convex ℝ (D x))
    {M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ x ∈ E, ∀ t ∈ D x, ∃ σ : Point m → ℝ, σ x = t ∧
      (∀ y ∈ E, σ y ∈ D y) ∧
      ∀ y ∈ E, ∀ z ∈ E, |σ y - σ z| ≤ M * ‖y - z‖) :
    Whitney {z : Point (m + 1) | ∃ y ∈ E, ∃ u ∈ D y, z = concatenate y (singletonCoord u)} := by
  let B := {z : Point (m + 1) | ∃ y ∈ E, ∃ u ∈ D y, z = concatenate y (singletonCoord u)}
  intro K hK
  have hM' : 0 ≤ 1 + M := add_nonneg zero_le_one hM
  obtain ⟨C, hC, hb⟩ := hw (K * (1 + M)) (mul_nonneg hK hM')
  refine ⟨C + K * ((1 + M) + 1), by positivity, ?_⟩
  rintro F hF _ ⟨x, hx, s, hsx, rfl⟩ _ ⟨y, hy, t, hty, rfl⟩
  obtain ⟨σ, rfl, hdσ, hlσ⟩ := hs x hx s hsx
  let p := fun z ↦ concatenate z (singletonCoord (σ z))
  have hm : MapsTo p E B := fun z hz ↦ ⟨z, hz, _, hdσ z hz, rfl⟩
  have hp : LipschitzOnWith ⟨1 + M, hM'⟩ p E := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    rw [dist_eq_norm, dist_eq_norm]
    exact graph_pair (hlσ z hz w hw)
  have hf : LocalBound E (F ∘ p) (K * (1 + M)) := by
    intro z hz
    have ht := (hp.continuousOn z hz).tendsto_nhdsWithin hm
    filter_upwards [ht.eventually (hF _ (hm hz)), self_mem_nhdsWithin] with w hw hw'
    rw [mul_assoc]
    exact hw.trans (mul_le_mul_of_nonneg_left (graph_pair (hlσ w hw' z hz)) hK)
  let w := concatenate y (singletonCoord t)
  have hxy : ‖x - y‖ ≤ ‖p x - w‖ := by
    unfold p w
    rw [Fourth.cat_sub]
    exact Fourth.norm_first _ _
  have hdist : ‖p y - w‖ ≤ ((1 + M) + 1) * ‖p x - w‖ := by
    calc
      _ ≤ ‖p y - p x‖ + ‖p x - w‖ := by
        simpa only [dist_eq_norm] using dist_triangle (p y) (p x) w
      _ = ‖p x - p y‖ + ‖p x - w‖ := by rw [norm_sub_rev (p y)]
      _ ≤ (1 + M) * ‖p x - w‖ + ‖p x - w‖ :=
        add_le_add ((graph_pair (hlσ x hx y hy)).trans
          (mul_le_mul_of_nonneg_left hxy hM')) le_rfl
      _ = _ := by ring
  have hv : |F (p y) - F w| ≤ K * ‖p y - w‖ :=
    segment_bound hF (vertical_segment hy (hd y hy) (hdσ y hy) hty)
  change |F (p x) - F w| ≤ _ * ‖p x - w‖
  calc
    _ ≤ |F (p x) - F (p y)| + |F (p y) - F w| := abs_sub_le _ _ _
    _ ≤ C * ‖p x - w‖ + K * (((1 + M) + 1) * ‖p x - w‖) :=
      add_le_add ((hb _ hf x hx y hy).trans (mul_le_mul_of_nonneg_left hxy hC))
        (hv.trans (mul_le_mul_of_nonneg_left hdist hK))
    _ = _ := by ring

#print axioms vertical_segment
#print axioms whitney_sections
end DefinableGradient.Cover
