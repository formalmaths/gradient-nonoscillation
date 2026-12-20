module

public import DefinableGradient.ObservationOriginalChart
public import DefinableGradient.AmbientMetric
import Mathlib.Tactic.Linarith

/-! # Smooth observation charts and their ambient extensions -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations.Pieces
open Matrix OMinimal Formula Minimum NormalChart Blocks


open Levels.BandCells
variable {m n q d : ℕ} {S : OMinimal} {B : Set (Point n)}
    {f : Point n → Point q}

/-- Lemma 8.4 (lem:obs-pieces), the coordinates of any linear projection
are linear expressions in the source coordinates, also for m = 0. -/
theorem projection_terms (π : Point n →L[ℝ] Point m) {x : Point d → Point n} (hx : Tuple x) :
    Tuple (fun t ↦ π (x t)) := by
  let A := toEuclideanLin.symm π.toLinearMap
  have hc : Tuple (fun _ : Point d ↦ flatten A) := fun _ ↦ Formula.const _
  have h := action_terms (a := m) (b := n) hc hx
  simpa only [unflat_flatten, A, LinearEquiv.apply_symm_apply] using! h

/-- Lemma 8.4 (lem:obs-pieces), the map h on the projected cell
is definable by quantifying over the original graph. -/
theorem projected_map (hn : 0 < n) (hf : S.DefMap B f)
    {π : Point n →L[ℝ] Point m} {h : Point m → Point q}
    (he : ∀ w ∈ B, h (π w) = f w) : S.DefMap (π '' B) h := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact RankAux.point_def _ _ _
  have hk := Nat.add_pos_left hm q
  have ht : Test S (fun z : Point (m + q) ↦
      ∃ w ∈ B, last m q z = f w ∧ fstCoord m q z = π w) := by
    apply exists_point hk hn
    have hw := second (m + q) n
    have hg := graph hf (Nat.add_pos_left hk _) hn hw ((second m q).lift n)
    have hp := ((first m q).lift n).eq (projection_terms π hw) S
    apply iff_test (hg.conj hp)
    exact fun _ ↦ and_assoc
  apply map_of_test
  apply iff_test ht
  intro z
  constructor
  · rintro ⟨w, hw, hf', hp⟩
    exact ⟨⟨w, hw, hp.symm⟩, by rw [hp, he w hw, hf']⟩
  · rintro ⟨⟨w, hw, hp⟩, hv⟩
    exact ⟨w, hw, hv.trans ((congrArg h hp.symm).trans (he w hw)), hp.symm⟩

/-- Lemma 8.4 (lem:obs-pieces), the extension k = h ∘ π on π⁻¹(π(B)).
The graph test works without any positive-dimensional assumption on π(B). -/
theorem pulled_map (hn : 0 < n) (hf : S.DefMap B f)
    {π : Point n →L[ℝ] Point m} {h : Point m → Point q}
    (he : ∀ w ∈ B, h (π w) = f w) :
    S.DefMap (π ⁻¹' (π '' B)) (h ∘ π) := by
  have hk := Nat.add_pos_left hn q
  have ht : Test S (fun z : Point (n + q) ↦
      ∃ w ∈ B, last n q z = f w ∧ π (fstCoord n q z) = π w) := by
    apply exists_point hk hn
    have hw := second (n + q) n
    have hg := graph hf (Nat.add_pos_left hk _) hn hw ((second n q).lift n)
    have hp := (projection_terms π ((first n q).lift n)).eq (projection_terms π hw) S
    apply iff_test (hg.conj hp)
    exact fun _ ↦ and_assoc
  apply map_of_test
  apply iff_test ht
  intro z
  constructor
  · rintro ⟨w, hw, hf', hp⟩
    exact ⟨⟨w, hw, hp.symm⟩, by rw [Function.comp_apply, hp, he w hw, hf']⟩
  · rintro ⟨⟨w, hw, hp⟩, hv⟩
    exact ⟨w, hw, hv.trans ((congrArg h hp.symm).trans (he w hw)), hp.symm⟩

/-- Lemma 8.4 (lem:obs-pieces), the linear projection and definable C¹
map on its open image, followed by the ambient extension. -/
theorem extension (hn : 0 < n) (hb : Cylinder S B)
    (hc : ContDiffOn ℝ 2 f B) (hd : S.DefMap B f) :
    (∃ m : ℕ, ∃ π : Point n →L[ℝ] Point m, ∃ h : Point m → Point q,
      IsOpen (π '' B) ∧ ContDiffOn ℝ 1 h (π '' B) ∧ S.DefMap (π '' B) h ∧ EqOn (h ∘ π) f B) ∧
    ∃ V : Set (Point n), ∃ k : Point n → Point q,
      IsOpen V ∧ S.DefSet V ∧ B ⊆ V ∧ S.DefMap V k ∧ ContDiffOn ℝ 1 k V ∧ EqOn k f B := by
  obtain ⟨m, U, π, ψ, ho, hs, hp, hm, hl, hr⟩ := cell_chart hb
  have hu : π '' B = U :=
    Subset.antisymm hp.image_subset (fun z hz ↦ ⟨ψ z, hm hz, hr hz⟩)
  subst U
  let h := f ∘ ψ
  have he : ∀ w ∈ B, h (π w) = f w := fun _ hw ↦ congrArg f (hl hw)
  have hh : ContDiffOn ℝ 1 h (π '' B) := (hc.of_le (by norm_num)).comp hs hm
  have hk := pulled_map hn hd he
  exact ⟨⟨m, π, h, ho, hh, projected_map hn hd he, fun _ hw ↦ he _ hw⟩,
    π ⁻¹' (π '' B), h ∘ π, ho.preimage π.continuous, S.domain hk, subset_preimage_image _ _,
    hk, hh.comp π.contDiff.contDiffOn (mapsTo_preimage _ _), fun _ hw ↦ he _ hw⟩

/-- Lemma 8.4 (lem:obs-pieces), simultaneous cylindrical decomposition
for f, restricted to the actual domain and including all lower cells. -/
theorem charts (hn : 0 < n) (hq : 0 < q) (hb : S.DefSet B) (hf : S.DefMap B f) :
    ∃ F ∈ Blocks.Part B, F.Finite ∧ ∀ U ∈ F, S.DefSet U ∧
      ∃ V : Set (Point n), ∃ k : Point n → Point q,
        IsOpen V ∧ S.DefSet V ∧ U ⊆ V ∧ S.DefMap V k ∧ ContDiffOn ℝ 1 k V ∧ EqOn k f U := by
  obtain ⟨F, hF, hp, h⟩ := trace_partition hq hb (f := fun _ : Unit ↦ f) (fun _ ↦ hf)
  refine ⟨F, hp, hF, ?_⟩
  intro U hu
  obtain ⟨hd, hc, hr⟩ := h U hu
  have hfu := S.defMap_subset hn hq hf hd (hp.1 U hu).1
  exact ⟨hd, (extension hn hc (hr ()) hfu).2⟩

#print axioms projection_terms
#print axioms projected_map
#print axioms pulled_map
#print axioms extension
#print axioms charts

end DefinableGradient.Observations.Pieces
