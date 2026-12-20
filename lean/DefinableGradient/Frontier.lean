module

public import DefinableGradient.Avoidance
public import DefinableGradient.Family
public import DefinableGradient.SliceCoordinates
public import DefinableGradient.DenseSlice
public import DefinableGradient.Extension
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Alternative proof of the dimension input for wall avoidance

We apply the top-dimensional case also in coordinate projections. An open subset of the
frontier would give a vertical fiber which is both dense and codense on an interval.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient
namespace Boundary

/-- Lemma 2.30 (lem:complete), alternative argument in dimension one. -/
theorem no_dense_fiber {E I : Set ℝ} (he : FiniteConvexUnion E)
    (hi : IsOpen I) (hc : Convex ℝ I) (hne : I.Nonempty)
    (h : ∀ V : Set ℝ, IsOpen V → V.Nonempty → V ⊆ I →
      ∃ y ∈ V, ∃ z ∈ V, y ∈ E ∧ z ∉ E) : False := by
  obtain ⟨P, hp, hconv, heq⟩ := he
  have hsub (A : Set ℝ) (ha : A ∈ P) : A ⊆ E := heq ▸ subset_sUnion_of_mem ha
  have hsingle (A : Set ℝ) (ha : A ∈ P) : (A ∩ I).Subsingleton := by
    have hlt (x y : ℝ) (hx : x ∈ A ∩ I) (hy : y ∈ A ∩ I) (hxy : x < y) : False := by
      obtain ⟨_, _, z, hz, _, hze⟩ := h (Ioo x y) isOpen_Ioo (nonempty_Ioo.mpr hxy)
        (Ioo_subset_Icc_self.trans (hc.ordConnected.out hx.2 hy.2))
      exact hze (hsub A ha ((hconv A ha).ordConnected.out hx.1 hy.1 (Ioo_subset_Icc_self hz)))
    intro x hx y hy
    exact le_antisymm (le_of_not_gt (hlt y x hy hx)) (le_of_not_gt (hlt x y hx hy))
  have hf : (E ∩ I).Finite := by
    apply (hp.biUnion (t := fun A ↦ A ∩ I) (fun A ha ↦ (hsingle A ha).finite)).subset
    rintro x ⟨hx, hi⟩
    rw [← heq] at hx
    obtain ⟨A, ha, hA⟩ := hx
    exact mem_biUnion ha ⟨hA, hi⟩
  obtain ⟨_, _, z, hz, _, hze⟩ := h I hi hne Subset.rfl
  obtain ⟨y, hy, _, _, hye, _⟩ := h _ (hi.sdiff hf.isClosed)
    ⟨z, hz, fun hz' ↦ hze hz'.1⟩ sdiff_subset
  exact hy.2 ⟨hye, hy.1⟩

/-- Lemma 2.30 (lem:complete), an open set in the closure meets the
interior densely when the frontier has empty interior. -/
theorem dense_interior {X : Type*} [TopologicalSpace X] {U A : Set X} (hu : IsOpen U)
    (h : U ⊆ closure A) (hf : interior (frontier A) = ∅) : U ⊆ closure (interior A) := by
  intro x hx
  by_contra hn
  have hs : U ∩ (closure (interior A))ᶜ ⊆ frontier A :=
    fun _ hy ↦ ⟨h hy.1, fun ha ↦ hy.2 (subset_closure ha)⟩
  have ht := interior_maximal hs (hu.inter isClosed_closure.isOpen_compl)
    (show x ∈ U ∩ (closure (interior A))ᶜ from ⟨hx, hn⟩)
  rw [hf] at ht
  exact ht

/-- Lemma 2.30 (lem:complete), transfer density to the projection of a strip. -/
theorem project_strip {X : Type*} [TopologicalSpace X] {U : Set X} {E : Set (X × ℝ)}
    {I V : Set ℝ} (hd : U ×ˢ I ⊆ closure E) (hv : IsOpen V) (hn : V.Nonempty)
    (hi : V ⊆ I) : U ⊆ closure (Prod.fst '' (E ∩ (univ ×ˢ V))) := by
  intro x hx
  obtain ⟨t, ht⟩ := hn
  apply mem_closure_iff.mpr
  intro W hw hW
  obtain ⟨p, hp, he⟩ := mem_closure_iff.mp (hd (show (x,t) ∈ U ×ˢ I from ⟨hx, hi ht⟩))
    _ (hw.prod hv) ⟨hW, ht⟩
  exact ⟨p.1, hp.1, p, ⟨he, trivial, hp.2⟩, rfl⟩

/-- Lemma 2.30 (lem:complete), the projection test in a fixed convex strip. -/
theorem strip_def {m : ℕ} (S : OMinimal) {E : Set (Point (m + 1))}
    (he : S.DefSet E) {V : Set ℝ} (hv : Convex ℝ V) :
    S.DefSet (OMinimal.fstCoord m 1 '' (E ∩ {x | x (Fin.natAdd m (0 : Fin 1)) ∈ V})) := by
  apply S.project
  rw [S.defSet_pos (Nat.succ_pos m)] at he ⊢
  have hp := S.polynomial (Nat.succ_pos m) (MvPolynomial.X (Fin.natAdd m (0 : Fin 1))) V hv
  exact (S.boolean (Nat.succ_pos m) he (by simpa using hp)).1

/-- Lemma 2.30 (lem:complete), full coordinate projection detects interior. -/
theorem small_interior {m : ℕ} (A : Set (Point m)) (h : dimension A < (m : EReal)) :
    interior A = ∅ := by
  by_contra hn
  have he : (fun x : Point m ↦ (WithLp.toLp 2 fun i ↦ x (Function.Embedding.refl (Fin m) i)
      : Point m)) = id := by funext x; rfl
  refine h.not_ge (le_sSup ?_)
  refine ⟨m, Function.Embedding.refl _, rfl, ?_⟩
  rw [he, image_id]
  exact ne_empty_iff_nonempty.mp hn

/-- Lemma 2.30 (lem:complete), empty interior precludes full dimension,
including the zero-dimensional case. -/
theorem small_of_interior {m : ℕ} (A : Set (Point m)) (h : interior A = ∅) :
    dimension A < (m : EReal) := by
  by_cases hm : 0 < m
  · have ht : dimension (A \ interior A) < (m : EReal) :=
      dimension_diff_interior_lt (m := ⟨m, hm⟩) A
    rwa [h, sdiff_empty] at ht
  obtain rfl : m = 0 := by omega
  rcases A.eq_empty_or_nonempty with rfl | hne
  · rw [dimension_empty, ← EReal.coe_natCast]
    exact EReal.bot_lt_coe _
  · rw [hne.eq_univ, interior_univ] at h
    exact (univ_nonempty.ne_empty h).elim

/-- Lemma 2.30 (lem:complete), definability of the strip projected
onto the first factor of the product. -/
theorem projected {m : ℕ} (S : OMinimal) {E : Set (Point (m + 1))}
    (he : S.DefSet E) {V : Set ℝ} (hv : Convex ℝ V) :
    S.DefSet (Prod.fst '' ((splitHomeo m ⁻¹' E) ∩ (univ ×ˢ V))) := by
  convert strip_def S he hv using 1
  ext x
  constructor
  · rintro ⟨⟨a,t⟩, ⟨ha, _, ht⟩, rfl⟩
    refine ⟨splitHomeo m (a,t), ⟨ha, ?_⟩, OMinimal.fstCoord_concat _ _⟩
    change Fin.append a.ofLp (singletonCoord t).ofLp (Fin.natAdd m (0 : Fin 1)) ∈ V
    rw [Fin.append_right]
    exact ht
  · rintro ⟨z, ⟨hz, hv⟩, rfl⟩
    exact ⟨(splitHomeo m).symm z, ⟨by simpa using hz, trivial, hv⟩, rfl⟩

/-- Lemma 2.30 (lem:complete), excluding a box in a definable boundary by
induction on the dimension and Baire's theorem on the base. -/
theorem empty_frontier_interior (S : OMinimal) (m : ℕ) (E : Set (Point m))
    (he : S.DefSet E) : interior (frontier E) = ∅ := by
  induction m with
  | zero =>
    rcases (S.defSet_zero E).mp he with rfl | rfl <;> simp
  | succ m ih =>
    by_contra hn
    obtain ⟨w, hw⟩ := ne_empty_iff_nonempty.mp hn
    obtain ⟨⟨x,t⟩, rfl⟩ := (splitHomeo m).surjective w
    have ho : IsOpen (splitHomeo m ⁻¹' interior (frontier E)) :=
      isOpen_interior.preimage (splitHomeo m).continuous
    have hm : splitHomeo m ⁻¹' interior (frontier E) ∈ 𝓝 (x,t) := ho.mem_nhds hw
    obtain ⟨U, hu, W, hw, hbox⟩ := mem_nhds_prod_iff.mp hm
    obtain ⟨a, b, ht, hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hw
    have hne : (Ioo a b).Nonempty := ⟨t, ht⟩
    have hub : (interior U).Nonempty := ⟨x, mem_interior_iff_mem_nhds.mpr hu⟩
    let A := splitHomeo m ⁻¹' E
    have hd : interior U ×ˢ Ioo a b ⊆ closure A ∩ closure Aᶜ := by
      intro p hp
      have hfr := interior_subset (show splitHomeo m p ∈ interior (frontier E) from
        hbox ⟨interior_subset hp.1, hi hp.2⟩)
      rw [frontier_eq_closure_inter_closure] at hfr
      unfold A
      rw [← preimage_compl, ← Homeomorph.preimage_closure, ← Homeomorph.preimage_closure]
      exact hfr
    have hproj (V : Set ℝ) (hv : IsOpen V) (hn : V.Nonempty) (hi : V ⊆ Ioo a b)
        (hc : Convex ℝ V) :
        interior U ⊆ closure (interior (Prod.fst '' (A ∩ (univ ×ˢ V)))) ∧
        interior U ⊆ closure (interior (Prod.fst '' (Aᶜ ∩ (univ ×ˢ V)))) := by
      constructor
      · exact dense_interior isOpen_interior (project_strip (hd.trans inter_subset_left) hv hn hi)
          (ih _ (projected S he hc))
      · exact dense_interior isOpen_interior (project_strip (hd.trans inter_subset_right) hv hn hi)
          (ih _ (projected S (S.complement he) hc))
    obtain ⟨y, _, hy⟩ := dense_slice_of_convex (E := A) isOpen_interior hub isOpen_Ioo hne hproj
    exact no_dense_fiber (vertical_def S he y) isOpen_Ioo (convex_Ioo a b) hne hy

open Minimum

/-- Lemma 2.30 (lem:complete), arbitrary coordinate projections are definable.
Use a variable for the projected point and the defining coordinate equalities. -/
theorem coord_def {n k : ℕ} (S : OMinimal) {E : Set (Point n)} (he : S.DefSet E)
    (i : Fin k ↪ Fin n) :
    S.DefSet ((fun x ↦ (WithLp.toLp 2 fun j ↦ x (i j) : Point k)) '' E) := by
  by_cases hk : 0 < k
  swap
  · obtain rfl : k = 0 := by omega
    exact S.all_zero _
  have hn : 0 < n := Nat.zero_lt_of_lt (i ⟨0, hk⟩).isLt
  let P := fun w : Point (k + n) ↦ ∀ j : Fin k, w (j.castAdd n) = w ((i j).natAdd k)
  have hp : Test S P := Test.all _ (fun j ↦ (Test.cmp S (j.castAdd n) ((i j).natAdd k)).2)
  have h := Test.exists_mem hk hn he hp
  unfold Test at h
  convert h using 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, fun j ↦ ?_⟩
    simp only [concatenate, WithLp.ofLp_toLp, Fin.append_left, Fin.append_right]
  · rintro ⟨x, hx, h⟩
    refine ⟨x, hx, ?_⟩
    ext j
    simpa only [concatenate, WithLp.ofLp_toLp, Fin.append_left, Fin.append_right] using (h j).symm

/-- Lemma 2.30 (lem:complete), closure preserves the coordinate dimension.
The only topological input specific to definability is the empty interior
of the frontier of a coordinate projection. -/
theorem dimension_closure (S : OMinimal) (m : ℕ) (E : Set (Point m)) (he : S.DefSet E) :
    dimension (closure E) = dimension E := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨k, i, rfl, h⟩
    let π := fun x : Point m ↦ (WithLp.toLp 2 fun j ↦ x (i j) : Point k)
    have hc : Continuous π := by unfold π; fun_prop
    have hsub : interior (π '' closure E) ⊆ closure (π '' E) :=
      interior_subset.trans (image_closure_subset_closure_image hc)
    have hfr := empty_frontier_interior S k (π '' E) (coord_def S he i)
    have hne : (closure (interior (π '' E))).Nonempty :=
      h.mono (dense_interior isOpen_interior hsub hfr)
    exact le_sSup ⟨k, i, rfl, closure_nonempty_iff.mp hne⟩
  · refine sSup_le ?_
    rintro _ ⟨k, i, rfl, h⟩
    exact le_sSup ⟨k, i, rfl, h.mono (interior_mono (image_mono subset_closure))⟩

/-- Lemma 2.30 (lem:complete), alternative proof of both cited dimension facts. -/
theorem dimension_input : FrontierDimensionStatement := by
  intro S m E he
  exact ⟨small_of_interior _ (empty_frontier_interior S m E he), dimension_closure S m E he⟩

/-- Lemma 2.30 (lem:complete). The original avoidance proof is applied to the
dimension facts just proved by the alternative Baire argument. -/
theorem avoidance : AvoidanceStatement :=
  avoidance_of_dimension dimension_input

#print axioms no_dense_fiber
#print axioms dense_interior
#print axioms project_strip
#print axioms strip_def
#print axioms small_interior
#print axioms small_of_interior
#print axioms projected
#print axioms empty_frontier_interior
#print axioms coord_def
#print axioms dimension_closure
#print axioms dimension_input
#print axioms avoidance

end Boundary
end DefinableGradient
