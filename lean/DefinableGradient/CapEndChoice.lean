module

public import DefinableGradient.CapEndOscDef
public import DefinableGradient.CoverSectionChoice

/-! # Admissible tolerances for the oscillation argument -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Cap.Endpoint
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp
variable {j l : ℕ+} {S : OMinimal} {O : Set (Point j)}
    {b w : ℝ} {G : Point j × ℝ → Point l} {A : Point j → Point l} {y : Point j}
open Levels.Choice
variable {Δ τ : Point j → ℝ}

/-- Lemma 5.3 (lem:cap-extension, after eq:cap-oscillation). The allowed
radii at y. Retain the strict factor two and the implication for Δ>0. -/
def radii (b w : ℝ) (G : Point j × ℝ → Point l) (A : Point j → Point l)
    (Δ : Point j → ℝ) (y : Point j) :=
  {r : Point 1 | r 0 ∈ Ioo 0 b ∧ (0 < Δ y →
    ∀ s ∈ Ioo 0 b, |s - w| < r 0 → 2 * ‖G (y, s) - A y‖ < Δ y)}

/-- Lemma 5.3 (lem:cap-extension). The choice sets are nonempty by
the fiberwise endpoint limit. -/
theorem radii_nonempty (hb : 0 < b)
    (hl : Tendsto (fun s ↦ G (y, s)) (𝓝[Ioo 0 b] w) (𝓝 (A y))) (Δ : Point j → ℝ) :
    (radii b w G A Δ y).Nonempty := by
  by_cases hp : 0 < Δ y
  · obtain ⟨d,hd,h⟩ := Metric.mem_nhdsWithin_iff.mp
      (Metric.tendsto_nhds.mp hl (Δ y / 2) (half_pos hp))
    refine ⟨singletonCoord (min d (b/2)),⟨lt_min hd (half_pos hb),
      (min_le_right _ _).trans_lt (half_lt_self hb)⟩,fun _ s hs h' ↦ ?_⟩
    have hd' : s ∈ Metric.ball w d := by
      rw [Metric.mem_ball,Real.dist_eq]
      exact h'.trans_le (min_le_left _ _)
    have hh : dist (G (y, s)) (A y) < Δ y / 2 := h ⟨hd',hs⟩
    rw [dist_eq_norm] at hh
    linarith
  exact ⟨singletonCoord (b/2),⟨half_pos hb,half_lt_self hb⟩,fun h ↦ (hp h).elim⟩

/-- Lemma 5.3 (lem:cap-extension). The graph test retains A and Δ as
quantified values. The endpoint distance is tested on both sides. -/
theorem radii_def (hd : S.DefSet O) (hg : DefGraph S (O ×ˢ Ioo 0 b) G)
    (ha : S.DefMap O A) (hΔ : S.DefScalar O Δ) (w : ℝ) :
    Cover.Fibers S (fun y ↦ {r | y ∈ O ∧ r ∈ radii b w G A Δ y}) := by
  let m := j.val
  let x := fstCoord m 1
  let u := fun z ↦ Formula.last m 1 z 0
  have hp := Nat.succ_pos m
  have h : Test S (fun z ↦ ∃ a : Point l, (x z ∈ O ∧ a = A (x z)) ∧
      ∃ d : ℝ, (x z ∈ O ∧ d = Δ (x z)) ∧ u z ∈ Ioo 0 b ∧
        (0 < d → ∀ s ∈ Ioo 0 b, 0 - u z < s - w ∧ s - w < u z →
          concatenate (x z) (singletonCoord s) ∈ tube O b ∧
          dist ((G ∘ readPair) (concatenate (x z) (singletonCoord s))) a < d * (2 : ℝ)⁻¹)) := by
    apply exists_point hp l.pos
    let k := m + 1 + l.val
    have hk := Nat.add_pos_left hp l.val
    have hx := (first m 1).lift l.val
    refine (graph ha hk j.pos hx (second _ _)).conj ?_
    apply exists_real hk
    have hu := ((second m 1 0).lift l.val).lift 1
    have ht := second k 1 0
    refine (scalar hΔ (Nat.succ_pos _) j.pos (hx.lift _) ht).conj
      ((hu.inSet S (convex_Ioo 0 b)).conj (both ((Formula.const 0).lt ht S) ?_))
    apply all_reals (Nat.succ_pos _)
    have hs := second (k+1) 1 0
    have hw := hs.sub (Formula.const w)
    refine both (hs.inSet S (convex_Ioo 0 b))
      (both ((((Formula.const 0).sub (hu.lift 1)).lt hw S).conj (hw.lt (hu.lift 1) S)) ?_)
    exact Rows.selector_ball_test (Nat.succ_pos _) (packed hd hg).2
      (((hx.lift 1).lift 1).cat hs.single) (((second (m+1) l.val).lift 1).lift 1)
      ((ht.lift 1).mul (Formula.const _))
  apply iff_test h
  intro z
  simp only [zero_sub]
  constructor
  · rintro ⟨_,⟨hy,rfl⟩,_,⟨_,rfl⟩,hr,h⟩
    refine ⟨hy,hr,fun hp s hs h' ↦ ?_⟩
    have he := (h hp s hs (abs_lt.mp h')).2
    rw [Function.comp_apply,readPair,fstCoord_concat,last_concat,dist_eq_norm] at he
    change ‖G (x z, s) - A (x z)‖ < Δ (x z) * (2 : ℝ)⁻¹ at he
    change 2 * ‖G (x z, s) - A (x z)‖ < Δ (x z)
    linarith
  · rintro ⟨hy,hr,h⟩
    refine ⟨_,⟨hy,rfl⟩,_,⟨hy,rfl⟩,hr,fun hp s hs h' ↦ ⟨over.mpr ⟨hy,hs⟩,?_⟩⟩
    have he := h hp s hs (abs_lt.mpr h')
    rw [Function.comp_apply,readPair,fstCoord_concat,last_concat,dist_eq_norm]
    change 2 * ‖G (x z, s) - A (x z)‖ < Δ (x z) at he
    change ‖G (x z, s) - A (x z)‖ < Δ (x z) * (2 : ℝ)⁻¹
    linarith

#print axioms radii
#print axioms radii_nonempty
#print axioms radii_def

end DefinableGradient.Cap.Endpoint
