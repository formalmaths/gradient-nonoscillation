module

public import DefinableGradient.CapObserveLevel

/-! # Equal-energy comparisons at the fixed-level closure -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Control
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Levels.Choice WithLp
variable (B : Sections)
local notation "μ" => B.C.m + 1
local notation "κ" => B.C.k.val
local notation "ℓ" => (Subtype.mk μ (Nat.succ_pos _) : ℕ+)
local notation "κ₂" => (Subtype.mk (κ + κ) (Nat.add_pos_left B.C.k.pos _) : ℕ+)

variable {y : Point (B.C.m + 1)} {s : ℝ}

/-- Lemma 5.8 (lem:cap-controls, eq:cap-limit-bound). Compare with
an exact level point within ε, using the reverse triangle inequality
on p and Cauchy–Schwarz on q, then let ε decrease to zero. -/
theorem limit_bound (hy : y ∈ B.O) (hs : s ∈ Ioo 0 B.radius)
    {z : Point κ} (_hz : z ∈ B.cap ∩ B.dirs y) (hf : B.L.f (y, z) = B.F (y, s))
    (v : Point μ) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ w ∈ B.dirs y, B.L.f (y, z) = B.L.f (y, w) →
      B.L.a y * |⟪B.vec y z - B.vec y w, toEuclideanLin (B.L.gbar y) v⟫| ≤
        B.C.H⁻¹ * (‖B.L.p (y, z)‖ + ‖B.L.p (y, w)‖) * R) :
    B.L.a y * |⟪B.vec y z - B.V (y, s),toEuclideanLin (B.L.gbar y) v⟫| ≤
      B.C.H⁻¹ * (‖B.L.p (y, z)‖ + ‖B.P (y, s)‖) * R := by
  have hu := (B.base.2.2 hy).1
  have ha := (Polar.Comparison.radius_data B.C B.L).2.1 y hu
  have ht := ((Polar.Comparison.metric_bounds B.C B.L).1 y hu).1
  have hH := zero_lt_one.trans_le B.C.bounds.1
  let F := fun ε : ℝ ↦ B.C.H⁻¹ * (‖B.L.p (y, z)‖ + (‖B.P (y, s)‖ + ε)) * R +
    B.L.a y * (ε * ‖v‖)
  have hc : Continuous F := by unfold F; fun_prop
  have he : F 0 = B.C.H⁻¹ * (‖B.L.p (y, z)‖ + ‖B.P (y, s)‖) * R := by simp [F]
  rw [← he]
  apply ge_of_tendsto (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨w,hw,hw',hh⟩ := approximate B hy hs (show 0 < ε from hε)
  have hp : ‖B.L.p (y, w)‖ ≤ ‖B.P (y, s)‖ + ε := by
    rw [add_comm _ ε,← sub_le_iff_le_add]
    exact (norm_sub_norm_le _ _).trans ((le_add_of_nonneg_left (norm_nonneg _)).trans hh.le)
  have hq := (le_add_of_nonneg_right (norm_nonneg _)).trans hh.le
  let g := toEuclideanLin (B.L.gbar y)
  have h' := DiskMetric.pair_transpose (B.L.gbar y) (B.V (y, s)) v
  rw [← ht] at h'
  have hb : |⟪B.vec y w - B.V (y, s),g v⟫| ≤ ε * ‖v‖ := by
    unfold g
    rw [inner_sub_left,covector B hu,h',← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
  have hd : B.vec y z - B.V (y, s) = (B.vec y z - B.vec y w) + (B.vec y w - B.V (y, s)) :=
    (sub_add_sub_cancel _ _ _).symm
  rw [hd,inner_add_left]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) ha.le).trans ?_
  rw [mul_add]
  exact add_le_add ((h w hw.2 (hf.trans hw'.symm)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl hp)
      (inv_pos.mpr hH).le) hR)) (mul_le_mul_of_nonneg_left hb ha.le)

#print axioms limit_bound

end DefinableGradient.Bands.Control
