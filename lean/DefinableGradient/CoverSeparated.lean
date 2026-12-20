module

public import DefinableGradient.CoverSectionChoice
public import DefinableGradient.CoverFinite
public import DefinableGradient.GenericOpen

/-! # Definable tests of finite vertical fibers in the plane -/

@[expose] public section
noncomputable section
open Set WithLp Filter Topology
namespace DefinableGradient.Cover
open Formula Minimum OMinimal
variable {S : OMinimal} {B : ℝ → Set ℝ}

/-- Lemma 2.37 (pre:cover), the exceptional set on a line is finite. -/
theorem line_frontier {A : Set (Point 1)} (ha : S.DefSet A) :
    (singletonCoord ⁻¹' frontier A).Finite := by
  have hl := (Boundary.dimension_input S 1 A ha).1
  have h0 : dimension (frontier A) ≤ 0 := by
    apply sSup_le
    rintro _ ⟨k, i, rfl, h⟩
    have hle : (k : EReal) ≤ dimension (frontier A) := le_sSup ⟨k, i, rfl, h⟩
    have hk := hle.trans_lt hl
    have hk' : k < 1 := by exact_mod_cast hk
    simp [show k = 0 by omega]
  have hi : Function.Injective singletonCoord := fun _ _ he ↦
    congrArg (fun x : Point 1 ↦ x 0) he
  exact (dimension_zero_finite (OMinimal.frontier_def ha) h0).preimage hi.injOn

/-- Lemma 2.37 (pre:cover), substitute two scalar terms in a planar relation. -/
theorem planar_member (hd : S.DefSet {z : Point 2 | z 1 ∈ B (z 0)})
    {k : ℕ} (hk : 0 < k) {u v : Point k → ℝ} (hu : Term u) (hv : Term v) :
    Test S (fun z ↦ v z ∈ B (u z)) := by
  exact (hu.single.cat hv.single).mem hk (by decide) hd

/-- Lemma 2.37 (pre:cover), the rational interval tests used to detect
variation of the fibers have finite frontiers. -/
theorem planar_test (hd : S.DefSet {z : Point 2 | z 1 ∈ B (z 0)}) :
    ∀ a b : ℚ, (frontier {x | (B x ∩ Ioo (a : ℝ) b).Nonempty}).Finite := by
  intro a b
  let A := {z : Point 1 | ∃ y, y ∈ B (z 0) ∧ y ∈ Ioo (a : ℝ) b}
  have ha : S.DefSet A := by
    apply exists_real one_pos (P := fun z y ↦ y ∈ B (z 0) ∧ y ∈ Ioo (a : ℝ) b)
    exact (planar_member hd (by decide) (first 1 1 0) (second 1 1 0)).conj
      ((second 1 1 0).inSet S (convex_Ioo _ _))
  have hc : Continuous singletonCoord :=
    (show ContDiff ℝ 1 singletonCoord from contDiff_euclidean.mpr fun _ ↦ contDiff_id).continuous
  exact (line_frontier ha).subset (hc.frontier_preimage_subset A)

#print axioms line_frontier
#print axioms planar_member
#print axioms planar_test

/-- Lemma 2.37 (pre:cover), one positive bound for heights and all
reciprocal gaps in a vertical fiber. -/
def Separates (A : Set ℝ) (R : ℝ) : Prop :=
  0 < R ∧ (∀ u ∈ A, |u| ≤ R) ∧
    ∀ u ∈ A, ∀ v ∈ A, u ≠ v → 1 ≤ R * |u - v|

/-- Lemma 2.37 (pre:cover), existence of the bound in a single finite fiber,
including the empty fiber. -/
theorem separates_finite {A : Set ℝ} (ha : A.Finite) : ∃ R, Separates A R := by
  obtain ⟨a, ha'⟩ := (ha.image (fun u ↦ |u|)).bddAbove
  obtain ⟨b, hb⟩ := ((ha.prod ha).image (fun p ↦ |p.1 - p.2|⁻¹)).bddAbove
  refine ⟨max 1 (max a b), zero_lt_one.trans_le (le_max_left _ _), ?_, ?_⟩
  · exact fun u hu ↦ (ha' (mem_image_of_mem _ hu)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · intro u hu v hv hne
    apply (inv_le_iff_one_le_mul₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).mp
    exact (hb (mem_image_of_mem _ (show (u,v) ∈ A ×ˢ A from ⟨hu,hv⟩))).trans
      ((le_max_right _ _).trans (le_max_right _ _))

/-- Lemma 2.37 (pre:cover), write the two estimates as polynomial tests,
using the positivity of the selected constant to remove the absolute value. -/
theorem separates_test (hd : S.DefSet {z : Point 2 | z 1 ∈ B (z 0)})
    {k : ℕ} (hk : 0 < k) {x R : Point k → ℝ} (hx : Term x) (hr : Term R) :
    Test S (fun w ↦ Separates (B (x w)) (R w)) := by
  have h₁ : Test S (fun w ↦ ∀ u ∈ B (x w), |u| ≤ R w) := by
    apply all_reals hk
    have hu := second k 1 0
    apply both (planar_member hd (Nat.succ_pos _) (hx.lift 1) hu)
    apply iff_test ((hu.le (hr.lift 1) S).conj
      (((Formula.const 0).sub hu).le (hr.lift 1) S))
    intro w
    simp only [zero_sub, abs_le']
  have h₂ : Test S (fun w ↦ ∀ u ∈ B (x w), ∀ v ∈ B (x w),
      u ≠ v → 1 ≤ |R w * (u - v)|) := by
    apply all_reals hk
    have hu := second k 1 0
    apply both (planar_member hd (Nat.succ_pos _) (hx.lift 1) hu)
    apply all_reals (Nat.succ_pos _)
    have hv := second (k + 1) 1 0
    apply both (planar_member hd (Nat.succ_pos _) ((hx.lift 1).lift 1) hv)
    apply both (((hu.lift 1).eq hv S).neg)
    have he := ((hr.lift 1).lift 1).mul ((hu.lift 1).sub hv)
    apply iff_test (((Formula.const 1).le he S).disj
      ((Formula.const 1).le ((Formula.const 0).sub he) S))
    intro w
    simp only [zero_sub, le_abs]
  apply iff_test (((Formula.const 0).lt hr S).conj (h₁.conj h₂))
  intro w
  unfold Separates
  apply and_congr_right
  intro h
  simp only [abs_mul, abs_of_pos h]

#print axioms Separates
#print axioms separates_finite
#print axioms separates_test

/-- Lemma 2.37 (pre:cover), cofinite open domain for local boundedness
and uniform separation of all points of a finite vertical fiber. -/
theorem planar_separated (hd : S.DefSet {z : Point 2 | z 1 ∈ B (z 0)})
    (hf : ∀ x, (B x).Finite) :
    ∃ V : Set ℝ, IsOpen V ∧ Vᶜ.Finite ∧
      ∀ x ∈ V, ∃ R : ℝ, 0 < R ∧ ∀ᶠ t in 𝓝 x,
        (∀ u ∈ B t, |u| ≤ R) ∧ ∀ u ∈ B t, ∀ v ∈ B t, u ≠ v → 1 ≤ R * |u - v| := by
  let P := fun x : Point 1 ↦ {r : Point 1 | Separates (B (x 0)) (r 0)}
  have hp : Fibers S P := separates_test hd (by decide) (first 1 1 0) (second 1 1 0)
  have hne (x : Point 1) (_ : x ∈ univ) : (P x).Nonempty := by
    obtain ⟨R, hR⟩ := separates_finite (hf (x 0))
    exact ⟨singletonCoord R, hR⟩
  obtain ⟨σ, hσ, hs⟩ := hp.choice one_pos one_pos (Test.true_test S 1) hne
  let r := fun x : Point 1 ↦ σ x 0
  have hr : S.DefScalar univ r := by
    unfold DefScalar
    have he : singletonCoord ∘ r = σ := by
      ext z i
      rw [Fin.fin_one_eq_zero i]
      rfl
    rwa [he]
  have hR (x : ℝ) : Separates (B x) (r (singletonCoord x)) := hs (singletonCoord x) trivial
  obtain ⟨W, hW, hcont⟩ := Generic.generic_continuous one_pos isOpen_univ hr
  have hc : Continuous singletonCoord :=
    (show ContDiff ℝ 1 singletonCoord from contDiff_euclidean.mpr fun _ ↦ contDiff_id).continuous
  refine ⟨singletonCoord ⁻¹' W, hW.op.preimage hc, ?_, ?_⟩
  · apply (line_frontier hW.defSet).subset
    intro x hx
    change singletonCoord x ∉ W at hx
    exact ⟨hW.dense (mem_univ _), fun hi ↦ hx (interior_subset hi)⟩
  intro x hx
  have hc' := (hcont.continuousAt (hW.op.mem_nhds hx)).comp hc.continuousAt
  refine ⟨r (singletonCoord x) + 1, (hR x).1.trans (lt_add_one _), ?_⟩
  filter_upwards [hc'.eventually_lt continuousAt_const (lt_add_one _)] with t ht
  exact ⟨fun u hu ↦ ((hR t).2.1 u hu).trans ht.le,
    fun u hu v hv hne ↦ ((hR t).2.2 u hu v hv hne).trans
      (mul_le_mul_of_nonneg_right ht.le (abs_nonneg _))⟩

#print axioms planar_separated

end DefinableGradient.Cover

