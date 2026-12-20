module

public import DefinableGradient.ArcCoords
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Coordinate reductions for a unary definable map

Lemma 2.54 (nri:s2:unary). Extend the vector graph by zero on the part
of [0,1] outside the original interval. Its projection to time and a single
coordinate can then use the unit-interval projection lemma.
-/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Unary
open Minimum OMinimal

/-- Lemma 2.54 (nri:s2:unary), zero extension to the closed unit interval.
No regularity of this extension at the endpoints is asserted. -/
theorem zero_extend (S : OMinimal) {k : ℕ+} {a : ℝ} (u : ℝ → Point k)
    (hu : S.DefMap (singletonCoord '' Ioo 0 a) (fun z ↦ u (z 0))) :
    S.DefMap (singletonCoord '' Icc (0 : ℝ) 1)
      (fun z ↦ (Ioo 0 a).indicator u (z 0)) := by
  let G := fun t : ℝ ↦ concatenate (singletonCoord t) (u t)
  let j := (0 : Fin 1).castAdd k.val
  have hn : 0 < 1 + k.val := by omega
  have hG : Test S (fun z ↦ z ∈ G '' Ioo 0 a) := by
    unfold DefMap at hu
    rw [image_image] at hu
    exact hu
  have interval (I : Set ℝ) (hi : Convex ℝ I) :
      Test S (fun z : Point (1 + k.val) ↦ z j ∈ I) := by
    apply (S.defSet_pos hn _).mpr
    simpa using S.polynomial hn (MvPolynomial.X j) I hi
  have hz : Test S (fun z : Point (1 + k.val) ↦ ∀ i : Fin k, z (i.natAdd 1) = 0) := by
    apply Test.all
    intro i
    apply (S.defSet_pos hn _).mpr
    simpa using S.polynomial hn (MvPolynomial.X (i.natAdd 1)) {0} (convex_singleton _)
  have h := (interval _ (convex_Icc 0 1)).conj
    (hG.disj ((interval _ (convex_Ioo 0 a)).neg.conj hz))
  unfold DefMap
  rw [image_image]
  unfold Test at h
  convert h using 1
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp only [mem_ofPred_eq, j, concatenate, singletonCoord, ofLp_toLp, Fin.append_left,
      Fin.append_right]
    refine ⟨ht, ?_⟩
    by_cases ha : t ∈ Ioo 0 a
    · left
      rw [indicator_of_mem ha]
      exact mem_image_of_mem _ ha
    · right
      rw [indicator_of_notMem ha]
      exact ⟨ha, fun _ ↦ rfl⟩
  · rintro ⟨ht, ⟨t, ha, rfl⟩ | ⟨ha, hzero⟩⟩
    · refine ⟨t, ?_, ?_⟩
      · simpa only [G, j, concatenate, singletonCoord, ofLp_toLp, Fin.append_left] using ht
      · change concatenate (singletonCoord t) ((Ioo 0 a).indicator u t) = G t
        rw [indicator_of_mem ha]
    · refine ⟨z j, ht, ?_⟩
      change concatenate (singletonCoord (z j)) ((Ioo 0 a).indicator u (z j)) = z
      rw [indicator_of_notMem ha]
      ext i
      cases i using Fin.addCases with
      | left i =>
        rw [Fin.fin_one_eq_zero i]
        simp only [concatenate, singletonCoord, j, ofLp_toLp, Fin.append_left]
      | right i => exact (Fin.append_right _ _ i).trans (hzero i).symm

/-- Lemma 2.54 (nri:s2:unary), extract definable coordinate functions on [0,1]
which agree with the original coordinates near zero from the right. -/
theorem extend_coords (S : OMinimal) {k : ℕ+} {a : ℝ} (u : ℝ → Point k)
    (hu : S.DefMap (singletonCoord '' Ioo 0 a) (fun z ↦ u (z 0))) :
    ∃ f : Fin k → ℝ → ℝ,
      (∀ i, S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ f i (x 0))) ∧
      ∀ i, ∀ t ∈ Ioo 0 (min a 1), f i t = u t i := by
  let v := (Ioo 0 a).indicator u
  refine ⟨fun i t ↦ v t i, Arc.coord_graph S v (zero_extend S u hu), ?_⟩
  intro i t ht
  have ha : t ∈ Ioo 0 a := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  simp only [v, indicator_of_mem ha]

/-- Lemma 2.54 (nri:s2:unary), derivative of a coordinate by the chain rule. -/
theorem deriv_coords {k : ℕ+} (u : ℝ → Point k) {t : ℝ}
    (hd : DifferentiableAt ℝ u t) (i : Fin k) :
    deriv (fun s ↦ u s i) t = deriv u t i := by
  let p : Point k →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) i
  exact (p.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv

/-- Lemma 2.54 (nri:s2:unary), recover the Euclidean limit from coordinate
limits along the same filter. -/
theorem tendsto_coords {k : ℕ+} {u : ℝ → Point k} {l : Filter ℝ} {z : Point k}
    (h : ∀ i, Tendsto (fun s ↦ u s i) l (𝓝 (z i))) : Tendsto u l (𝓝 z) := by
  have hp : Tendsto (fun s ↦ (u s).ofLp) l (𝓝 z.ofLp) := tendsto_pi_nhds.mpr h
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).tendsto z.ofLp).comp hp

#print axioms zero_extend
#print axioms extend_coords
#print axioms deriv_coords
#print axioms tendsto_coords

end DefinableGradient.Unary

