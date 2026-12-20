module

public import DefinableGradient.ReturnExclusionWitnessGradient

/-! # Direction, angular speed and signed radial velocity -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Return

open Bands Levels.Choice Levels.EnergyBands ScalarCounts
local notation "𝔸" => Icc (1 / 2 : ℝ) 1
local notation "𝕍" => Icc (3 / 5 : ℝ) (9 / 10)
variable (D : CapData)
local notation "μ" => (D.C.m + 1)
local notation "κ" => D.C.k.val
variable {ν : Point D.C.k × ℝ} {W₆ W₈ W₉ : Set (Point D.C.m)}
    {O : Set (Point (D.C.m + 1))} {a : Point D.C.m → ℝ}
    {g : Point D.C.m × ℝ → Point D.C.m × ℝ}
    {E : Fin 2 → Point D.C.m → ℝ} {𝒢 : Set (Point (D.C.m + 1) → ℝ)}
variable {n : ℕ} {y : Point n → Point (D.C.m + 1)} {z : Point n → Point D.C.k}
    {e r : Point n → ℝ}

/-- Proposition 6.8 (prop:return, nri:witness). Test either actual
velocity block at a direction in the sphere domain. -/
theorem witness_velocity {k : ℕ} {v : Point n → Point k}
    {f : Point μ × Point κ → Point k} (hf : OnProduct D.C.S (sphere D.C) f)
    (hn : 0 < n) (hy : Tuple y) (hz : Tuple z) (hv : Tuple v) :
    Test D.C.S (fun i ↦ z i ∈ D.dirs (y i) ∧ v i = f (y i,z i)) := by
  have hd : DefPairMap D.C.S (sphere D.C) f := hf
  have h := graph (Rows.packed_def hd) hn (Nat.add_pos_right _ D.C.k.pos) (hy.cat hz) hv
  apply iff_test h
  intro i
  simp only [Rows.packed,Rows.joint,mem_preimage,Function.comp_apply,unpack_cat]
  exact Iff.rfl

/-- Proposition 6.8 (prop:return, nri:witness). Quantify the actual
velocities and the gradient of the width quotient. Compare norms
by squaring, preserving the signed strict test separately. -/
theorem witness_speed (hd : D.C.S.DefMap O (gradient (Lift.Annulus.quotient a)))
    (i : Fin 2) (hn : 0 < n) (hy : Tuple y) (hz : Tuple z) :
    Test D.C.S (fun p ↦ y p ∈ O ∧ z p ∈ D.dirs (y p) ∧
      0 < orientation i * witnessRate D a (y p) (z p) ∧
      ‖D.L.Z (y p,z p)‖ ≤ |witnessRate D a (y p) (z p)|) := by
  have ht : Test D.C.S (fun p ↦ ∃ u : Point μ, ∃ v : Point κ, ∃ w : Point μ,
      (z p ∈ D.dirs (y p) ∧ u = D.L.Y (y p,z p)) ∧
      (z p ∈ D.dirs (y p) ∧ v = D.L.Z (y p,z p)) ∧
      (y p ∈ O ∧ w = gradient (Lift.Annulus.quotient a) (y p)) ∧
      0 < orientation i * ⟪w,u⟫ ∧ ‖v‖^2 ≤ ⟪w,u⟫^2) := by
    apply exists_point hn (Nat.succ_pos _)
    apply exists_point (Nat.add_pos_left hn _) D.C.k.pos
    apply exists_point (Nat.add_pos_right _ D.C.k.pos) (Nat.succ_pos _)
    have hm := Nat.add_pos_right (n + μ + κ) (Nat.succ_pos D.C.m)
    have ha := ((hy.lift μ).lift κ).lift μ
    have hb := ((hz.lift μ).lift κ).lift μ
    have hu := ((second n μ).lift κ).lift μ
    have hv := (second (n + μ) κ).lift μ
    have hw := second (n + μ + κ) μ
    have hg := ProfileJet.inner_term hw hu
    exact (witness_velocity D (Comparison.Y_def D.C D.L) hm ha hb hu).conj
      ((witness_velocity D (Comparison.Z_def D.C D.L) hm ha hb hv).conj
        ((graph hd hm (Nat.succ_pos _) ha hw).conj
          (((Formula.const 0).lt ((Formula.const (orientation i)).mul hg) D.C.S).conj
            (hv.sq.le hg.sq D.C.S))))
  apply iff_test ht
  intro p
  rw [witnessRate,← inner_gradient_left,← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _),sq_abs]
  constructor
  · rintro ⟨_,_,_,⟨hz',rfl⟩,⟨_,rfl⟩,⟨hy',rfl⟩,hh⟩
    exact ⟨hy',hz',hh⟩
  · exact fun h ↦ ⟨_,_,_,⟨h.2.1,rfl⟩,⟨h.2.1,rfl⟩,⟨h.1,rfl⟩,h.2.2⟩

#print axioms witness_velocity
#print axioms witness_speed


end DefinableGradient.Polar.Exclusion
