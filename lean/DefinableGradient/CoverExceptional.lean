module

public import DefinableGradient.CoverLineDerivative
public import DefinableGradient.Frontier
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Exceptional bases for vertical slices with an interval -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Cover
open Formula Minimum OMinimal

variable {m : ℕ} {S : OMinimal} {E : Set (Point (m + 1))}

/-- Lemma 2.37 (pre:cover), the bases where the vertical fiber contains
a nonempty open interval. -/
def thickBases (E : Set (Point (m + 1))) : Set (Point m) :=
  {x | ∃ a b : ℝ, a < b ∧ ∀ t : ℝ, t ∈ Ioo a b → concatenate x (singletonCoord t) ∈ E}

/-- Lemma 2.37 (pre:cover), the interval condition can be tested by
quantifying two endpoints and the varying height. -/
theorem thick_def (hd : S.DefSet E) : S.DefSet (thickBases E) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact S.all_zero _
  apply exists_real hm (P := fun x a ↦ ∃ b : ℝ, a < b ∧
    ∀ t : ℝ, t ∈ Ioo a b → concatenate x (singletonCoord t) ∈ E)
  apply exists_real (Nat.succ_pos _)
  let a := (second m 1 0).lift 1
  let b := second (m + 1) 1 0
  apply Test.conj (a.lt b S)
  apply all_reals (Nat.succ_pos _)
  let t := second (m + 1 + 1) 1 0
  apply both (((a.lift 1).lt t S).conj (t.lt (b.lift 1) S))
  exact ((((first m 1).lift 1).lift 1).cat t.single).mem
    (Nat.succ_pos _) (Nat.succ_pos _) hd

/-- Lemma 2.37 (pre:cover). A vertical fiber outside the exceptional
set is a finite union of convex sets that contain no two distinct points. -/
theorem finite_off_thick (hd : S.DefSet E) {x : Point m} (hx : x ∉ thickBases E) :
    {t : ℝ | concatenate x (singletonCoord t) ∈ E}.Finite := by
  obtain ⟨P, hp, hc, heq⟩ := vertical_def S hd x
  rw [← heq]
  apply hp.sUnion
  intro A hA
  have hs : A ⊆ {t : ℝ | concatenate x (singletonCoord t) ∈ E} :=
    heq ▸ subset_sUnion_of_mem hA
  have hlt {a b : ℝ} (ha : a ∈ A) (hb : b ∈ A) (hab : a < b) : False :=
    hx ⟨a, b, hab, fun _ ht ↦ hs ((hc A hA).ordConnected.out ha hb (Ioo_subset_Icc_self ht))⟩
  exact Set.Subsingleton.finite (fun _ ha _ hb ↦
    le_antisymm (le_of_not_gt (hlt hb ha)) (le_of_not_gt (hlt ha hb)))

/-- Lemma 2.37 (pre:cover), an empty interior implies that the projection
of the complement in each open vertical strip is dense. Definability makes
the interior of that projection dense as well. -/
theorem strip_dense (hd : S.DefSet E) (hi : interior E = ∅)
    {a b : ℝ} (hab : a < b) :
    Dense (interior (Prod.fst '' ((splitHomeo m ⁻¹' Eᶜ) ∩ (univ ×ˢ Ioo a b)))) := by
  let A := Prod.fst '' ((splitHomeo m ⁻¹' Eᶜ) ∩ (univ ×ˢ Ioo a b))
  have ha : S.DefSet A := Boundary.projected S (S.complement hd) (convex_Ioo _ _)
  have hsub : univ ⊆ closure A := by
    intro x _
    apply mem_closure_iff.mpr
    intro U hu hx
    by_contra h
    have hs : splitHomeo m '' (U ×ˢ Ioo a b) ⊆ E := by
      rintro _ ⟨⟨y,t⟩, ⟨hy, ht⟩, rfl⟩
      by_contra hn
      exact h ⟨y, hy, (y,t), ⟨hn, trivial, ht⟩, rfl⟩
    have ho := (splitHomeo m).isOpenMap _ (hu.prod (isOpen_Ioo (a := a) (b := b)))
    obtain ⟨t, ht⟩ := nonempty_Ioo.mpr hab
    exact notMem_empty _ (hi ▸ interior_maximal hs ho
      (mem_image_of_mem (splitHomeo m) (show (x,t) ∈ U ×ˢ Ioo a b from ⟨hx, ht⟩)))
  exact fun x ↦ Boundary.dense_interior isOpen_univ hsub
    (Boundary.empty_frontier_interior S m A ha) (mem_univ x)

#print axioms thickBases
#print axioms thick_def
#print axioms finite_off_thick
#print axioms strip_dense

/-- Lemma 2.37 (pre:cover), alternative argument in arbitrary dimension.
Intersect the dense open sets for the rational strips. Any base in this
intersection must have a vertical fiber with empty interior. -/
theorem vertical_exceptional (hd : S.DefSet E) (hi : interior E = ∅) :
    ∃ B : Set (Point m), S.DefSet B ∧ interior B = ∅ ∧
      ∀ x ∉ B, {t : ℝ | concatenate x (singletonCoord t) ∈ E}.Finite := by
  refine ⟨thickBases E, thick_def hd, ?_, fun _ hx ↦ finite_off_thick hd hx⟩
  let J := {p : ℚ × ℚ // (p.1 : ℝ) < (p.2 : ℝ)}
  let D := fun p : J ↦ interior (Prod.fst '' ((splitHomeo m ⁻¹' Eᶜ) ∩
    (univ ×ˢ Ioo (p.val.1 : ℝ) (p.val.2 : ℝ))))
  have h : Dense (⋂ p : J, D p) :=
    dense_iInter_of_isOpen (fun _ ↦ isOpen_interior) (fun p ↦ strip_dense hd hi p.property)
  by_contra hne
  obtain ⟨x, hx, hmem⟩ := h.inter_open_nonempty _ isOpen_interior
    (ne_empty_iff_nonempty.mp hne)
  obtain ⟨a, b, hab, hall⟩ := interior_subset hx
  obtain ⟨r, hr, hrb⟩ := exists_rat_btwn hab
  obtain ⟨s, hrs, hs⟩ := exists_rat_btwn hrb
  let p : J := ⟨(r,s), hrs⟩
  obtain ⟨⟨y,t⟩, ⟨ht, _, ht'⟩, he⟩ := interior_subset (mem_iInter.mp hmem p)
  change y = x at he
  subst y
  exact ht (hall t ⟨hr.trans ht'.1, ht'.2.trans hs⟩)

/-- Lemma 2.37 (pre:cover). In dimension two, only finitely many
abscissas can have infinite vertical fibers when the set has empty
interior. The entire exceptional set is itself definable. -/
theorem planar_exceptional {S : OMinimal} {E : Set (Point 2)}
    (hd : S.DefSet E) (hi : interior E = ∅) :
    ∃ B : Set ℝ, B.Finite ∧ S.DefSet (singletonCoord '' B) ∧
      ∀ x ∉ B, {t : ℝ | concatenate (singletonCoord x) (singletonCoord t) ∈ E}.Finite := by
  obtain ⟨D, hdD, he, hf⟩ := vertical_exceptional (m := 1) hd hi
  have hg : Generic.Good S (interior D) ∅ := by
    rw [he]
    exact ⟨Subset.rfl, isOpen_empty, by simpa using S.difference hdD hdD, subset_closure⟩
  have hfin : D.Finite := by simpa using line_exceptional hdD hg
  have hinj : Function.Injective singletonCoord :=
    fun _ _ h ↦ congrArg (fun x : Point 1 ↦ x 0) h
  have hsur : Function.Surjective singletonCoord := by
    intro x
    refine ⟨x 0, ?_⟩
    ext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  exact ⟨singletonCoord ⁻¹' D, hfin.preimage hinj.injOn,
    by rwa [image_preimage_eq D hsur], fun x hx ↦ hf _ hx⟩

#print axioms vertical_exceptional
#print axioms planar_exceptional
end DefinableGradient.Cover
