module

public import DefinableGradient.CapEndOscillation

/-! # Definability of the joint endpoint limsup -/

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

/-- Lemma 5.3 (lem:cap-extension, eq:cap-oscillation). Quantify the output
of A, the strict thresholds, the radii and the points of the cylinder.
The test defines the actual joint limsup, including when its value is zero. -/
theorem oscillation_def (hd : S.DefSet O) (hb : 0 < b) (hw : w = 0 ∨ w = b)
    (hbd : Bornology.IsBounded (G '' (O ×ˢ Ioo 0 b)))
    (hg : DefGraph S (O ×ˢ Ioo 0 b) G) (ha : S.DefMap O A) :
    S.DefScalar O (oscillation O b w G A) := by
  obtain ⟨hD,hG⟩ := packed hd hg
  apply Barrier.NoReturn.by_bounds
  intro n hn u r hu hr
  have h : Test S (fun i ↦ ∃ a : Point l, (u i ∈ O ∧ a = A (u i)) ∧
      ∀ t > r i, ∃ d > (0 : ℝ), ∀ x ∈ tube O b, ‖x - pair (u i,w)‖^2 < d^2 →
        x ∈ tube O b ∧ dist ((G ∘ readPair) x) a < t) := by
    apply exists_point hn l.pos
    let k := n + l.val
    have hk : 0 < k := Nat.add_pos_left hn _
    refine (graph ha hk j.pos (hu.lift _) (second _ _)).conj ?_
    apply all_reals hk
    refine both (((hr.lift _).lift 1).lt (second _ _ 0) S) ?_
    apply exists_real (Nat.succ_pos _)
    refine ((Formula.const 0).lt (second _ _ 0) S).conj ?_
    apply all_points (Nat.succ_pos _) (Nat.succ_pos _)
    let m := j.val + 1
    have hm := Nat.add_pos_right (k+1+1) (Nat.succ_pos j.val)
    have hx := second (k+1+1) m
    have hy := (((hu.lift l.val).lift 1).lift 1).lift m
    have hp := hy.cat (Formula.const w).single
    have hδ := (second (k+1) 1 0).lift m
    have ht := ((second k 1 0).lift 1).lift m
    have hv := (((second n l.val).lift 1).lift 1).lift m
    refine both (hx.mem hm (Nat.succ_pos _) hD)
      (both ((hx.sub hp).sq.lt hδ.sq S) (Rows.selector_ball_test hm hG hx hv ht))
  apply iff_test h
  intro i
  constructor
  · rintro ⟨_,⟨hi,rfl⟩,h⟩
    refine ⟨hi,(oscillation_le hb hw hbd hi _).mpr ?_⟩
    intro t ht
    obtain ⟨d,hd,hx⟩ := h t ht
    exact ⟨d,hd,fun x hh he ↦ (hx x hh he).2⟩
  · rintro ⟨hi,h⟩
    refine ⟨_,⟨hi,rfl⟩,?_⟩
    intro t ht
    obtain ⟨d,hd,hx⟩ := (oscillation_le hb hw hbd hi _).mp h t ht
    exact ⟨d,hd,fun x hh he ↦ ⟨hh,hx x hh he⟩⟩

#print axioms oscillation_def

end DefinableGradient.Cap.Endpoint
