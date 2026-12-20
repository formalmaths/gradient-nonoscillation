module

public import DefinableGradient.ReturnExclusionRadialFinite

/-! # The defining formula for isolated points of a fiber -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Levels Cover

variable {m k : ℕ} {S : OMinimal} {B : Point m → Set (Point k)}

/-- Proposition 6.8 (prop:return, eq:return-isolated). Isolation is
a first-order test: quantify a positive radius and exclude every
other point in the open ball in the same fiber. -/
theorem isolated_test (hk : 0 < k)
    (hd : Test S (fun z : Point (m + k) ↦ last m k z ∈ B (fstCoord m k z))) :
    Test S (fun z : Point (m + k) ↦ last m k z ∈ B (fstCoord m k z) ∧
      ∀ᶠ u in 𝓝 (last m k z), u ∈ B (fstCoord m k z) → u = last m k z) := by
  have hm := Nat.add_pos_right m hk
  apply hd.conj
  have ht : Test S (fun z : Point (m + k) ↦ ∃ r : ℝ, 0 < r ∧
      ∀ u : Point k, u ∈ B (fstCoord m k z) →
        ‖u - last m k z‖^2 < r^2 → u = last m k z) := by
    apply exists_real hm
    have hr := second (m + k) 1 0
    apply ((Formula.const 0).lt hr S).conj
    apply all_points (Nat.succ_pos _) hk
    have hu := second (m + k + 1) k
    have hx := ((first m k).lift 1).lift k
    have hv := ((second m k).lift 1).lift k
    have hh := (hx.cat hu).mem (Nat.add_pos_right _ hk) hm
      (show S.DefSet {z : Point (m + k) | last m k z ∈ B (fstCoord m k z)} from hd)
    refine both ?_ (both ((hu.sub hv).sq.lt (hr.lift k).sq S) (hu.eq hv S))
    apply iff_test hh
    intro z
    simp only [mem_ofPred_eq,fstCoord_concat,last_concat]
  apply iff_test ht
  intro z
  rw [Filter.Eventually,Metric.mem_nhds_iff]
  apply exists_congr
  intro r
  apply and_congr_right
  intro hr
  have h (u : Point k) : u ∈ Metric.ball (last m k z) r ↔ ‖u - last m k z‖^2 < r^2 := by
    rw [Metric.mem_ball,dist_eq_norm,sq_lt_sq₀ (norm_nonneg _) hr.le]
  exact ⟨fun h' u hu hb ↦ h' u hb ((h u).mp hu),fun h' u hb hu ↦ h' ((h u).mpr hu) hb⟩

/-- Proposition 6.8 (prop:return, eq:return-radial-count and
eq:return-level-count). The isolated points of every fiber of a
definable family have one simultaneous cardinal bound. -/
theorem point_uniform (hk : 0 < k)
    (hd : Test S (fun z : Point (m + k) ↦ last m k z ∈ B (fstCoord m k z))) :
    ∃ n : ℕ+, ∀ x, {z ∈ B x | ∀ᶠ u in 𝓝 z, u ∈ B x → u = z}.encard ≤ n.val := by
  let A := fun x ↦ {z ∈ B x | ∀ᶠ u in 𝓝 z, u ∈ B x → u = z}
  have ht := isolated_test hk hd
  apply finite_point_uniform (B := A) hk ht
  intro x
  have h : S.DefSet (A x) := by
    have hx : Tuple (fun _ : Point k ↦ x) := fun i ↦ Formula.const (x i)
    have hv := (hx.cat (identity k)).mem hk (Nat.add_pos_right m hk)
      (show S.DefSet {z : Point (m + k) | last m k z ∈ A (fstCoord m k z)} from ht)
    apply iff_test (Q := fun z ↦ z ∈ A x) hv
    intro z
    simp only [mem_ofPred_eq,fstCoord_concat,last_concat]
  refine isolated_finite h ?_
  intro z hz
  exact hz.2.mono fun _ hu h' ↦ hu h'.1

#print axioms isolated_test
#print axioms point_uniform

end DefinableGradient.Polar.Exclusion
