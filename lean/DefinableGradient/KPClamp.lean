module

public import DefinableGradient.Quantifiers
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Definable lifts inside a band

Lemma 2.37 (pre:cover), the band case of Kurdyka–Parusiński Lemma 1.1.
Use a line between the given heights, moved away from the finite boundaries
by clamping. This preserves the larger of the two scalar Lipschitz constants.
-/

@[expose] public section
noncomputable section
open Set
open scoped NNReal
namespace DefinableGradient.KP
open Formula Minimum OMinimal

local notation "I" => Icc (0 : ℝ) 1
local notation "T" => singletonCoord '' I

variable (S : OMinimal) {f g : ℝ → ℝ} {a b : ℝ} {C H K : ℝ≥0}

/-- Lemma 2.37 (pre:cover), KP 1.1. Project two scalar graph values
and test the polynomial conditions selecting the clamped value. -/
theorem clamp_graph (hf : S.DefScalar T (fun x ↦ f (x 0)))
    (hg : S.DefScalar T (fun x ↦ g (x 0))) (p : ℝ → ℝ → ℝ)
    (hp : ∀ {r u v : Point 4 → ℝ}, Term r → Term u → Term v →
      Test S (fun x ↦ r x = p (u x) (v x))) :
    S.DefScalar T (fun x ↦ p (f (x 0)) (g (x 0))) := by
  have h : Test S (fun x : Point 2 ↦ ∃ w : Point 2,
      (fstCoord 1 1 x ∈ T ∧ w 0 = f (fstCoord 1 1 x 0)) ∧
      (fstCoord 1 1 x ∈ T ∧ w 1 = g (fstCoord 1 1 x 0)) ∧
      last 1 1 x 0 = p (w 0) (w 1)) := by
    apply exists_point (by decide : 0 < 2) (by decide : 0 < 2)
    have ht := (first 1 1).lift 2
    have hw := second 2 2
    exact (scalar hf (by decide) one_pos ht (hw 0)).conj
      ((scalar hg (by decide) one_pos ht (hw 1)).conj
        (hp (((second 1 1) 0).lift 2) (hw 0) (hw 1)))
  apply scalar_of_test
  apply iff_test h
  intro x
  constructor
  · rintro ⟨w, ⟨ht, hu⟩, ⟨_, hv⟩, he⟩
    exact ⟨ht, he.trans (congrArg₂ p hu hv)⟩
  · rintro ⟨ht, he⟩
    exact ⟨WithLp.toLp 2 ![f (fstCoord 1 1 x 0), g (fstCoord 1 1 x 0)],
      ⟨ht, rfl⟩, ⟨ht, rfl⟩, he⟩

/-- Lemma 2.37 (pre:cover), KP 1.1. Moving the lower barrier up by
a constant and taking the maximum preserves definability and the given bound. -/
theorem clamp_max (hf : S.DefScalar T (fun x ↦ f (x 0)))
    (hg : S.DefScalar T (fun x ↦ g (x 0))) (lf : LipschitzOnWith K f I)
    (lg : LipschitzOnWith K g I) (δ : ℝ) :
    S.DefScalar T (fun x ↦ max (f (x 0) + δ) (g (x 0))) ∧
      LipschitzOnWith K (fun t ↦ max (f t + δ) (g t)) I := by
  constructor
  · apply clamp_graph S hf hg (fun u v ↦ max (u + δ) v)
    intro r u v hr hu hv
    have hm := hu.add (Formula.const δ)
    have hc := hm.le hv S
    apply iff_test ((hc.conj (hr.eq hv S)).disj (hc.neg.conj (hr.eq hm S)))
    intro x
    by_cases h : u x + δ ≤ v x <;> simp [h, max_def]
  · apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    rw [Real.dist_eq]
    apply (abs_max_sub_max_le_max _ _ _ _).trans
    rw [add_sub_add_right_eq_sub, ← Real.dist_eq, ← Real.dist_eq]
    exact max_le (lf.dist_le_mul x hx y hy) (lg.dist_le_mul x hx y hy)

/-- Lemma 2.37 (pre:cover), KP 1.1. Moving the upper barrier down by
a constant and taking the minimum preserves definability and the given bound. -/
theorem clamp_min (hf : S.DefScalar T (fun x ↦ f (x 0)))
    (hg : S.DefScalar T (fun x ↦ g (x 0))) (lf : LipschitzOnWith K f I)
    (lg : LipschitzOnWith K g I) (δ : ℝ) :
    S.DefScalar T (fun x ↦ min (f (x 0) - δ) (g (x 0))) ∧
      LipschitzOnWith K (fun t ↦ min (f t - δ) (g t)) I := by
  constructor
  · apply clamp_graph S hf hg (fun u v ↦ min (u - δ) v)
    intro r u v hr hu hv
    have hm := hu.sub (Formula.const δ)
    have hc := hm.le hv S
    apply iff_test ((hc.conj (hr.eq hm S)).disj (hc.neg.conj (hr.eq hv S)))
    intro x
    by_cases h : u x - δ ≤ v x <;> simp [h, min_def]
  · apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    rw [Real.dist_eq]
    apply (abs_min_sub_min_le_max _ _ _ _).trans
    rw [sub_sub_sub_cancel_right, ← Real.dist_eq, ← Real.dist_eq]
    exact max_le (lf.dist_le_mul x hx y hy) (lg.dist_le_mul x hx y hy)

/-- Lemma 2.37 (pre:cover), KP 1.1. In a band with both ends infinite,
linear interpolation suffices. -/
theorem clamp_full (a b : ℝ) (C H : ℝ≥0) :
    ∃ u : ℝ → ℝ, S.DefScalar T (fun x ↦ u (x 0)) ∧
      LipschitzOnWith (max (C * H) ‖b - a‖₊) u I ∧
      u 0 = a ∧ u 1 = b ∧ ∀ t ∈ I, u t ∈ (univ : Set ℝ) := by
  let u := fun t : ℝ ↦ a + (b - a) * t
  refine ⟨u, ?_, ?_, by simp [u], by simp [u], fun _ _ ↦ mem_univ _⟩
  · apply scalar_of_test
    have hx := (first 1 1) 0
    have hp := (Formula.const a).add ((Formula.const (b - a)).mul hx)
    apply iff_test ((hx.inSet S (convex_Icc 0 1)).conj (((second 1 1) 0).eq hp S))
    intro x
    apply and_congr_left
    intro _
    constructor
    · intro ht
      exact ⟨_, ht, PiLp.ext (fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl)⟩
    · rintro ⟨t, ht, he⟩
      rw [← he]
      exact ht
  · suffices h : LipschitzOnWith ‖b - a‖₊ u I from h.weaken (le_max_right _ _)
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x _ y _
    rw [coe_nnNorm, Real.norm_eq_abs, Real.dist_eq, Real.dist_eq]
    unfold u
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul]

/-- Lemma 2.37 (pre:cover), KP 1.1. If only the lower end is finite,
clamp the interpolated height from below with a positive margin. -/
theorem clamp_above (hf : S.DefScalar T (fun x ↦ f (x 0)))
    (lf : LipschitzOnWith (C * H) f I) (ha : a ∈ Ioi (f 0)) (hb : b ∈ Ioi (f 1)) :
    ∃ u : ℝ → ℝ, S.DefScalar T (fun x ↦ u (x 0)) ∧
      LipschitzOnWith (max (C * H) ‖b - a‖₊) u I ∧
      u 0 = a ∧ u 1 = b ∧ ∀ t ∈ I, u t ∈ Ioi (f t) := by
  obtain ⟨v, hv, lv, h₀, h₁, _⟩ := clamp_full S a b C H
  let δ := min (a - f 0) (b - f 1)
  have hd : 0 < δ := lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)
  obtain ⟨hdv, hlv⟩ := clamp_max S hf hv (lf.weaken (le_max_left _ _)) lv δ
  refine ⟨_, hdv, hlv, ?_, ?_, ?_⟩
  · rw [h₀, max_eq_right]
    rw [add_comm]
    exact le_sub_iff_add_le.mp (min_le_left _ _)
  · rw [h₁, max_eq_right]
    rw [add_comm]
    exact le_sub_iff_add_le.mp (min_le_right _ _)
  · intro t _
    exact lt_of_lt_of_le (lt_add_of_pos_right _ hd) (le_max_left _ _)

/-- Lemma 2.37 (pre:cover), KP 1.1. If only the upper end is finite,
clamp the interpolated height from above with a positive margin. -/
theorem clamp_below (hg : S.DefScalar T (fun x ↦ g (x 0)))
    (lg : LipschitzOnWith (C * H) g I) (ha : a ∈ Iio (g 0)) (hb : b ∈ Iio (g 1)) :
    ∃ u : ℝ → ℝ, S.DefScalar T (fun x ↦ u (x 0)) ∧
      LipschitzOnWith (max (C * H) ‖b - a‖₊) u I ∧
      u 0 = a ∧ u 1 = b ∧ ∀ t ∈ I, u t ∈ Iio (g t) := by
  obtain ⟨v, hv, lv, h₀, h₁, _⟩ := clamp_full S a b C H
  let δ := min (g 0 - a) (g 1 - b)
  have hd : 0 < δ := lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)
  obtain ⟨hdv, hlv⟩ := clamp_min S hg hv (lg.weaken (le_max_left _ _)) lv δ
  refine ⟨_, hdv, hlv, ?_, ?_, ?_⟩
  · rw [h₀, min_eq_right]
    exact le_sub_comm.mp (min_le_left _ _)
  · rw [h₁, min_eq_right]
    exact le_sub_comm.mp (min_le_right _ _)
  · intro t _
    exact lt_of_le_of_lt (min_le_left _ _) (sub_lt_self _ hd)

/-- Lemma 2.37 (pre:cover), KP 1.1. Over a compact parameter interval
the width has a positive minimum. After the lower clamp, move the upper
barrier down by at most half that minimum to stay strictly above the lower one. -/
theorem clamp_between (hf : S.DefScalar T (fun x ↦ f (x 0)))
    (hg : S.DefScalar T (fun x ↦ g (x 0)))
    (lf : LipschitzOnWith (C * H) f I) (lg : LipschitzOnWith (C * H) g I)
    (hlt : ∀ t ∈ I, f t < g t) (ha : a ∈ Ioo (f 0) (g 0)) (hb : b ∈ Ioo (f 1) (g 1)) :
    ∃ u : ℝ → ℝ, S.DefScalar T (fun x ↦ u (x 0)) ∧
      LipschitzOnWith (max (C * H) ‖b - a‖₊) u I ∧
      u 0 = a ∧ u 1 = b ∧ ∀ t ∈ I, u t ∈ Ioo (f t) (g t) := by
  obtain ⟨v, hv, lv, h₀, h₁, hvf⟩ := clamp_above S hf lf ha.1 hb.1
  obtain ⟨s, hs, hm⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) (lg.continuousOn.sub lf.continuousOn)
  let δ := min (min (g 0 - a) (g 1 - b)) ((g s - f s) / 2)
  have h : 0 < g s - f s := sub_pos.mpr (hlt s hs)
  have hd : 0 < δ := lt_min (lt_min (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)) (half_pos h)
  obtain ⟨hdv, hlv⟩ := clamp_min S hg hv (lg.weaken (le_max_left _ _)) lv δ
  refine ⟨_, hdv, hlv, ?_, ?_, ?_⟩
  · rw [h₀, min_eq_right]
    exact le_sub_comm.mp ((min_le_left _ _).trans (min_le_left _ _))
  · rw [h₁, min_eq_right]
    exact le_sub_comm.mp ((min_le_left _ _).trans (min_le_right _ _))
  · intro t ht
    refine ⟨lt_min ?_ (hvf t ht), lt_of_le_of_lt (min_le_left _ _) (sub_lt_self _ hd)⟩
    have hh : δ < g s - f s := (min_le_right _ _).trans_lt (half_lt_self h)
    exact lt_sub_comm.mp (hh.trans_le (hm ht))

#print axioms clamp_graph
#print axioms clamp_max
#print axioms clamp_min
#print axioms clamp_full
#print axioms clamp_above
#print axioms clamp_below
#print axioms clamp_between

end DefinableGradient.KP
