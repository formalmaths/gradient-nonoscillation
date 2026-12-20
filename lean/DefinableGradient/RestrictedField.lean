module

public import DefinableGradient.Observations
public import DefinableGradient.GradientDef
public import DefinableGradient.FrameTest
public import DefinableGradient.BlockRotateRank
public import DefinableGradient.GraphStatements
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Definability of the gradient field and its zero extension -/
@[expose] public section
noncomputable section
open Set Matrix
namespace DefinableGradient
open Formula Minimum OMinimal NormalChart

/-- Corollary 8.6 (cor:obs-blocks) and Lemma 2.44 (lem:minimal-graph).
Positive definiteness allows the graph of the negative metric gradient
to be tested by the equation −M v = ∇F, without an inverse matrix term. -/
theorem field_equation {d : ℕ} {M : Point d → Mat d} {F : Point d → ℝ}
    (z v : Point d) (hm : (M z).PosDef) :
    -toEuclideanLin (M z) v = gradient F z ↔ v = -metricGradient M F z := by
  have hu : IsUnit (M z).det := isUnit_iff_ne_zero.mpr hm.det_pos.ne'
  unfold metricGradient
  constructor
  · intro he
    rw [← he, map_neg, neg_neg, ← Rotation.act_mul, nonsing_inv_mul _ hu,
      Rotation.act_one]
  · rintro rfl
    rw [map_neg, neg_neg, ← Rotation.act_mul, mul_nonsing_inv _ hu, Rotation.act_one]

/-- Lemma 2.44 (eq:graph-extended-field), Proposition 2.52 (nri:s2:blocks),
Corollary 8.6 (cor:obs-blocks). Quantify over the tuple of entries of the
metric matrix and substitute its action into the restricted gradient graph. -/
theorem metric_field_def {S : OMinimal} {d : ℕ+} {B Ω : Set (Point d)}
    {M : Point d → Mat d} {F : Point d → ℝ} {X : Point d → Point d}
    (hΩ : Ω ⊆ B) (ho : IsOpen Ω) (hc : ContDiffOn ℝ 1 F Ω) (hf : S.DefScalar Ω F)
    (hm : MetricValues B M) (hd : S.DefMatrix B M)
    (hx : ∀ z ∈ Ω, X z = -metricGradient M F z) : S.DefMap Ω X := by
  let n := d.val
  have hn : 0 < n := d.pos
  let z := fstCoord n n
  let v := last n n
  have hM : S.DefMap B (flatten ∘ M) := hd
  have hg := gradient_def S ho hc hf
  have hk := Nat.add_pos_left hn n
  have ht := Nat.add_pos_left hk (n * n)
  have htest : Test S (fun t ↦ ∃ a : Point (n * n),
      (z t ∈ B ∧ a = (flatten ∘ M) (z t)) ∧
      z t ∈ Ω ∧ 0 - toEuclideanLin (unflat n n a) (v t) = gradient F (z t)) := by
    apply exists_point hk (Nat.mul_pos hn hn)
    have hz := (first n n).lift (n * n)
    have ha := second (n + n) (n * n)
    have hzero : Tuple (fun _ : Point (n + n + n * n) ↦ (0 : Point n)) :=
      fun _ ↦ Formula.const 0
    exact (graph hM ht hn hz ha).conj (graph hg ht hn hz
      (hzero.sub (action_terms (a := n) (b := n) ha ((second n n).lift _))))
  apply map_of_test
  apply iff_test htest
  intro t
  change _ ↔ z t ∈ Ω ∧ v t = X (z t)
  constructor
  · rintro ⟨_, ⟨hb, rfl⟩, h, he⟩
    rw [Function.comp_apply, unflat_flatten, zero_sub, field_equation _ _ (hm _ hb).2] at he
    exact ⟨h, he.trans (hx _ h).symm⟩
  · rintro ⟨h, he⟩
    refine ⟨_, ⟨hΩ h, rfl⟩, h, ?_⟩
    rw [Function.comp_apply, unflat_flatten, zero_sub, field_equation _ _ (hm _ (hΩ h)).2]
    exact he.trans (hx _ h)

#print axioms field_equation
#print axioms metric_field_def

namespace Observations

/-- Corollary 8.6 (cor:obs-blocks). The restriction to any definable subset of
the flow domain has a definable graph, with no openness requirement on V. -/
theorem restricted_field : RestrictedFieldStatement := by
  intro S d L ε β M Ω F X J x f V hV hd
  have hx := metric_field_def f.domain f.openDomain f.regular f.definableF
    f.metric f.definableM f.field
  have hn := Nat.add_pos_left d.pos d.val
  have hz := first d.val d.val
  apply map_of_test
  apply iff_test ((hz.mem hn d.pos hd).conj (graph hx hn d.pos hz (second d.val d.val)))
  exact fun _ ↦ ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hV h.1, h.2⟩⟩

/-- Corollary 8.6 (cor:obs-blocks), after the definability step. The only
remaining inputs are Lemma 8.4 and Theorem 2.22. -/
theorem block_variation_of_pieces_block (hp : ObservationPiecesStatement)
    (hb : BlockAssertionStatement) : BlockVariationStatement :=
  block_variation_of_dependencies restricted_field hp hb

#print axioms restricted_field
#print axioms block_variation_of_pieces_block

end Observations

namespace LocalFlow

variable {S : OMinimal} {d : ℕ+} {L ε : ℝ} {β : ℚ} {M : Point d → Mat d}
  {Ω : Set (Point d)} {F : Point d → ℝ} {X : Point d → Point d}
  {J : Set ℝ} {x : ℝ → Point d}

/-- Lemma 2.44 (eq:graph-extended-field). Extend X by zero off Ω. -/
theorem zero_field (f : LocalFlow S d L ε β M Ω F X J x) :
    S.DefMap univ (Ω.indicator X) := by
  have h := Observations.restricted_field S d L ε β M Ω F X J x f Ω Subset.rfl
    f.definableDomain
  have hn := Nat.add_pos_left d.pos d.val
  have hz := first d.val d.val
  have hv := second d.val d.val
  have hzero : Tuple (fun _ : Point (d.val + d.val) ↦ (0 : Point d)) :=
    fun _ ↦ Formula.const 0
  apply map_of_test
  apply iff_test ((graph h hn d.pos hz hv).disj
    ((hz.mem hn d.pos f.definableDomain).neg.conj (hv.eq hzero S)))
  intro t
  by_cases ht : fstCoord d.val d.val t ∈ Ω <;> simp [ht]

/-- Lemma 2.44 (eq:graph-extended-field). Rotate the zero extension and
differentiate the rotated path on the original time interval. -/
theorem rotated_zero_field (f : LocalFlow S d L ε β M Ω F X J x)
    (R : Point d ≃ₗᵢ[ℝ] Point d) :
    let Y := R ∘ Ω.indicator X ∘ R.symm
    S.DefMap univ Y ∧ (∀ z ∈ Ω, Y (R z) = R (X z)) ∧ (∀ z ∉ Ω, Y (R z) = 0) ∧
      ∀ t ∈ J, HasDerivAt (R ∘ x) (Y (R (x t))) t := by
  intro Y
  have h₁ (z) (hz : z ∈ Ω) : Y (R z) = R (X z) := by simp [Y, hz]
  refine ⟨?_, h₁, ?_, ?_⟩
  · simpa only [image_univ, R.surjective.range_eq] using rotate_graph f.zero_field R R
  · intro z hz
    simp [Y, hz]
  · intro t ht
    rw [h₁ _ (f.range ht)]
    exact (R.hasFDerivAt.comp_hasDerivAt t (f.flow t ht))

#print axioms zero_field
#print axioms rotated_zero_field

open Time Blocks

/-- Lemma 2.44 (lem:minimal-graph, eq:graph-scalar-case). If the last coordinate alone is
normal to the chosen graph, Lemma 2.39 bounds chains of the rotated path,
contradicting unbounded alternation. -/
theorem graph_codim_two (f : LocalFlow S d L ε β M Ω F X J x)
    (hcross : ScalarCrossingStatement) {𝓓 : Set (Set ℝ)} (ht : IsTimeFilter J 𝓓)
    {A : Set (Point d)} (hA : S.DefSet A) (hu : UnboundedAlternation J 𝓓 x A)
    (R : Point d ≃ₗᵢ[ℝ] Point d) {l : ℕ} (hl : l < d.val) {b : ℝ → Point l}
    (hb : CompleteOpenType S J 𝓓 J b)
    (hcoord : ∀ t ∈ J, ∃ w : Point (d.val - l), SplitCoords (R (x t)) (b t) w) :
    l + 2 ≤ d.val := by
  by_contra hn
  have hd : d = dim l 1 := Subtype.ext (show d.val = l + 1 from by omega)
  subst d
  have he (t) (ht' : t ∈ J) : fstCoord l 1 (R (x t)) = b t := by
    obtain ⟨w, _, hw⟩ := hcoord t ht'
    ext i
    exact (hw (i.castAdd 1) (i.castAdd _) rfl).trans (Fin.append_left _ _ _)
  have hc : CompleteOpenType S J 𝓓 J (fstCoord l 1 ∘ R ∘ x) := by
    intro E hE
    have eq : J ∩ (fstCoord l 1 ∘ R ∘ x) ⁻¹' E = J ∩ b ⁻¹' E := by
      ext t
      simp only [mem_inter_iff, mem_preimage, Function.comp_apply]
      exact and_congr_right fun h ↦ iff_of_eq (congrArg (fun y ↦ y ∈ E) (he t h))
    rw [eq]
    exact hb E hE
  obtain ⟨hY, _, _, hflow⟩ := f.rotated_zero_field R
  obtain ⟨D, hD, N, hchains⟩ := hcross S l J 𝓓 ht (R '' A) (rotate_defSet hA R)
    _ hY (R ∘ x) (R.contDiff.comp_contDiffOn f.path) hflow hc
  have hv := (rotated_alternation R x A J 𝓓).mpr hu
  obtain ⟨I, hI, hi, hx⟩ := hv D hD (N.val + 1) (Nat.succ_pos _)
  exact hx.ne_empty (hchains I hI hi)

#print axioms graph_codim_two
end LocalFlow

end DefinableGradient
