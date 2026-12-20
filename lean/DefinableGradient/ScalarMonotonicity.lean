module

public import DefinableGradient.ScalarVelocity
public import DefinableGradient.UnarySmooth
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The right-hand germ in the o-minimal monotonicity theorem -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.ScalarCounts
open Formula OMinimal Minimum

attribute [local instance] finite_sign

/-- Lemma 2.39 (lem:scalar-crossing), unary derivative sign in the proof
of the one-sided monotonicity theorem used on the velocity. -/
theorem derivative_sign_germ {S : OMinimal} {f : ℝ → ℝ}
    (hf : S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ f (x 0))) :
    ∃ c : SignValue, ∀ᶠ r in 𝓝[>] (0 : ℝ), Real.sign (deriv f r) = c.val := by
  have hder := Arc.deriv_def S f hf
  have hfreq : ∃ᶠ r in 𝓝[>] (0 : ℝ), ∃ c : SignValue, Real.sign (deriv f r) = c.val :=
    (Eventually.of_forall fun r ↦ ⟨⟨_,Real.sign_apply_eq _⟩,rfl⟩).frequently
  obtain ⟨c,hc⟩ := frequently_exists.mp hfreq
  have htest : Test S (fun x : Point 1 ↦ x ∈ singletonCoord '' Icc (0 : ℝ) 1 ∧
      Real.sign (deriv f (x 0)) = c.val) := by
    have h : Test S (fun x : Point 1 ↦ ∃ d : ℝ,
        (x ∈ singletonCoord '' Icc (0 : ℝ) 1 ∧ d = deriv f (x 0)) ∧ Real.sign d = c.val) := by
      apply exists_real one_pos
      exact (scalar hder (by decide) one_pos (first 1 1) (second 1 1 0)).conj
        (sign_test (second 1 1 0) S c.val)
    apply iff_test h
    exact fun x ↦ ⟨fun ⟨_,⟨hx,rfl⟩,hd⟩ ↦ ⟨hx,hd⟩,fun hx ↦ ⟨_,⟨hx.1,rfl⟩,hx.2⟩⟩
  have hline := S.line ((S.defSet_pos one_pos _).mp htest)
  refine ⟨c,(Unary.right_interval hline ?_).mono fun _ hr ↦ hr.2⟩
  exact (hc.and_eventually (Ioo_mem_nhdsGT (show 0 < (1 : ℝ) by norm_num))).mono
    fun r hr ↦ ⟨mem_image_of_mem _ ⟨hr.2.1.le,hr.2.2.le⟩,hr.1⟩

/-- Lemma 2.39 (lem:scalar-crossing), the needed instance of unary
monotonicity. The three derivative signs give strict monotonicity in
either direction or constancy, on an open interval of class C¹. -/
theorem right_monotonicity {S : OMinimal} {f : ℝ → ℝ}
    (hf : S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ f (x 0))) :
    ∃ a ∈ Ioo (0 : ℝ) 1, ContDiffOn ℝ 1 f (Ioo 0 a) ∧
      (StrictMonoOn f (Ioo 0 a) ∨ StrictAntiOn f (Ioo 0 a) ∨
        ∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo 0 a, f x = f y) := by
  obtain ⟨b,hb,hs⟩ := Unary.near_smooth S f hf
  obtain ⟨c,hc⟩ := derivative_sign_germ hf
  obtain ⟨d,hd,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hc
  let a := min b d
  have ha : a ∈ Ioo (0 : ℝ) 1 := ⟨lt_min hb.1 hd,(min_le_left b d).trans_lt hb.2⟩
  have hs' := hs.mono (Ioo_subset_Ioo (le_rfl : (0 : ℝ) ≤ 0) (min_le_left b d))
  have hsign (x : ℝ) (hx : x ∈ interior (Ioo 0 a)) : Real.sign (deriv f x) = c.val :=
    hh (Ioo_subset_Ioo le_rfl (min_le_right b d) (interior_subset hx))
  refine ⟨a,ha,hs',?_⟩
  rcases c.property with hn | he | hp
  · right; left
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _) hs'.continuousOn
    intro x hx
    have hneg := (hsign x hx).trans hn
    by_contra! h
    rcases h.eq_or_lt with he | hpos
    · rw [← he,Real.sign_zero] at hneg
      norm_num at hneg
    · rw [Real.sign_of_pos hpos] at hneg
      norm_num at hneg
  · right; right
    have hz (x : ℝ) (hx : x ∈ interior (Ioo 0 a)) : deriv f x = 0 :=
      Real.sign_eq_zero_iff.mp ((hsign x hx).trans he)
    have hd' := (hs'.differentiableOn one_ne_zero).mono interior_subset
    have h₁ := monotoneOn_of_deriv_nonneg (convex_Ioo 0 a) hs'.continuousOn hd'
      (fun x hx ↦ (hz x hx).ge)
    have h₂ := antitoneOn_of_deriv_nonpos (convex_Ioo 0 a) hs'.continuousOn hd'
      (fun x hx ↦ (hz x hx).le)
    intro x hx y hy
    rcases le_total x y with hxy | hyx
    · exact le_antisymm (h₁ hx hy hxy) (h₂ hx hy hxy)
    · exact le_antisymm (h₂ hy hx hyx) (h₁ hy hx hyx)
  · left
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) hs'.continuousOn
    intro x hx
    have hpos := (hsign x hx).trans hp
    by_contra! h
    rcases h.eq_or_lt with he | hneg
    · rw [he,Real.sign_zero] at hpos
      norm_num at hpos
    · rw [Real.sign_of_neg hneg] at hpos
      norm_num at hpos

/-- Lemma 2.39 (lem:scalar-crossing). On a sufficiently short right-hand
interval, a monotone germ has fixed sign. A point on the opposite side
of zero gives a suitable upper endpoint. -/
theorem sign_of_monotone_germ {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (h : StrictMonoOn f (Ioo 0 a) ∨ StrictAntiOn f (Ioo 0 a) ∨
      ∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo 0 a, f x = f y) :
    ∃ c : SignValue, ∀ᶠ t in 𝓝[>] (0 : ℝ), Real.sign (f t) = c.val := by
  have near {d : ℝ} (hd : 0 < d) : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 d := Ioo_mem_nhdsGT hd
  rcases h with hi | hd | hc
  · by_cases hn : ∃ x ∈ Ioo 0 a, f x ≤ 0
    · obtain ⟨x,hx,hn⟩ := hn
      refine ⟨⟨-1,Or.inl rfl⟩,(near hx.1).mono ?_⟩
      intro t ht
      exact Real.sign_of_neg ((hi ⟨ht.1,ht.2.trans hx.2⟩ hx ht.2).trans_le hn)
    · refine ⟨⟨1,Or.inr (Or.inr rfl)⟩,(near ha).mono ?_⟩
      exact fun t ht ↦ Real.sign_of_pos (lt_of_not_ge fun hh ↦ hn ⟨t,ht,hh⟩)
  · by_cases hp : ∃ x ∈ Ioo 0 a, 0 ≤ f x
    · obtain ⟨x,hx,hp⟩ := hp
      refine ⟨⟨1,Or.inr (Or.inr rfl)⟩,(near hx.1).mono ?_⟩
      intro t ht
      exact Real.sign_of_pos (hp.trans_lt (hd ⟨ht.1,ht.2.trans hx.2⟩ hx ht.2))
    · refine ⟨⟨-1,Or.inl rfl⟩,(near ha).mono ?_⟩
      exact fun t ht ↦ Real.sign_of_neg (lt_of_not_ge fun hh ↦ hp ⟨t,ht,hh⟩)
  · obtain ⟨x,hx⟩ := nonempty_Ioo.mpr ha
    exact ⟨⟨_, Real.sign_apply_eq (f x)⟩,(near ha).mono
      fun t ht ↦ congrArg Real.sign (hc t ht x hx)⟩

#print axioms derivative_sign_germ
#print axioms right_monotonicity
#print axioms sign_of_monotone_germ
end DefinableGradient.ScalarCounts
