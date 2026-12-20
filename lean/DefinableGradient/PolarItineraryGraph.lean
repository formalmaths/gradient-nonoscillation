module

public import DefinableGradient.PolarItineraryFilter

/-! # The graph along a fixed transverse direction -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Height
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open FrameRows ExteriorOrder

variable (C : Excursions.Data) {t : ℝ} {y : Point C.m}

open FrameCalc FrameSmooth
variable {Ξ : Mat C.k} {S : Matrix (Fin C.k) (Fin C.m) ℝ}

variable {E : Set (Point (C.m + 1))} {τ : ℝ}

variable {φ : ℝ → Point (C.m + 1)}

variable {p : ℕ+} {l : Point (C.m + 1) → Point p}

variable {𝓐 𝓒 : Set (Set (Point (dim C.m C.k)))}
  {f : Point (dim C.m C.k) → Point p}

variable {v : Point C.k}

/-- Theorem 4.8 (nri:polar). The embedding γ along the fixed
vector w = Ξϖ. -/
def gamma (w : Point C.k) (z : Point (C.m + 1)) : Point (dim C.m C.k) :=
  concatenate (fstCoord C.m 1 z) (C.h (fstCoord C.m 1 z) + z (Fin.last C.m) • w)

/-- Theorem 4.8 (nri:polar). Graph of γ for the parameter w. -/
theorem gamma_def (w : Point C.k) : C.S.DefMap (smallDomain C) (gamma C w) := by
  let d := C.m + C.k.val
  let n := C.m + 1 + d
  let q := fstCoord (C.m + 1) d
  have hn : 0 < n := Nat.add_pos_left (Nat.succ_pos _) _
  have h : Test C.S (fun z : Point n ↦ ∃ u : Point C.k,
      (fstCoord C.m 1 (q z) ∈ C.U ∧ u = C.h (fstCoord C.m 1 (q z))) ∧
      last (C.m + 1) d z = concatenate (fstCoord C.m 1 (q z))
        (u + q z (Fin.last C.m) • w)) := by
    apply exists_point hn C.k.pos
    have hx := ((first C.m 1).lift d).lift C.k.val
    have hu := second n C.k.val
    have hr := ((first (C.m + 1) d).lift C.k.val) (Fin.last C.m)
    exact (InverseGraph.map_test (Nat.add_pos_left hn _) C.k.pos C.graph.2.1 hx hu).conj
      (((second (C.m + 1) d).lift C.k.val).eq
        (hx.cat (fun i ↦ (hu i).add (hr.mul (Formula.const (w i))))) C.S)
  apply map_of_test
  apply iff_test (((first (C.m + 1) d).mem hn (Nat.succ_pos _) (small C).1.2.1).conj h)
  intro z
  apply and_congr_right
  intro hq
  constructor
  · rintro ⟨_,⟨_,rfl⟩,hh⟩
    exact hh
  exact fun hh ↦ ⟨_,⟨hq.1.1,rfl⟩,hh⟩

/-- Theorem 4.8 (nri:polar). The norm of a pure vertical displacement. -/
theorem vertical_norm (w : Point C.k) : ‖concatenate (0 : Point C.m) w‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),Fourth.norm_cat,
    norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add]

/-- Theorem 4.8 (nri:polar). The position lies in the ε-ball and
the vertical increment has norm at most ‖Ξϖ‖. -/
theorem gamma_bounded (w : Point C.k) :
    Bornology.IsBounded (gamma C w '' smallDomain C) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨C.ε + ‖w‖,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have hp := C.position.1 hz.1.1
  rw [Metric.mem_ball,dist_zero_right] at hp
  refine (norm_le_norm_sub_add _ (C.P (fstCoord C.m 1 z))).trans ?_
  have he : ‖gamma C w z - C.P (fstCoord C.m 1 z)‖ ≤ ‖w‖ := by
    erw [gamma,C.position.2 _ hz.1.1,Fourth.cat_sub,sub_self,add_sub_cancel_left,
      vertical_norm C,norm_smul,Real.norm_of_nonneg hz.1.2.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hz.2.le
  exact (add_le_add he hp.le).trans_eq (add_comm _ _)

#print axioms gamma
#print axioms gamma_def
#print axioms vertical_norm
#print axioms gamma_bounded

end DefinableGradient.Polar.Height
