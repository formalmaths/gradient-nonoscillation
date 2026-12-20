module

public import DefinableGradient.CapObserveRestrict

/-! # Equal-level comparisons and approximation in the prescribed closure -/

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

/-- Lemma 5.8 (lem:cap-controls, eq:cap-metric). Pair the
contravariant vector with the metric using symmetry and invertibility. -/
theorem covector {y} (hy : y ∈ B.C.polarDomain) (z : Point κ) (v : Point μ) :
    ⟪B.vec y z,toEuclideanLin (B.L.gbar y) v⟫ = ⟪B.L.q (y,z),v⟫ := by
  obtain ⟨ht,hg⟩ := (Polar.Comparison.metric_bounds B.C B.L).1 _ hy
  have h := DiskMetric.pair_transpose (B.L.gbar y) (B.vec y z) v
  rw [← ht] at h
  rw [h,CapData.vec,← Rotation.act_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),
    Rotation.act_one]

/-- Lemma 5.8 (lem:cap-controls, eq:cap-level-bound). Apply the
lifted bound to the realizing pairs, preserving the factor H⁻¹. -/
theorem level_bound (hy : y ∈ B.C.polarDomain) {r : ℕ}
    (γ : Fin r → Point μ → Point (κ + κ))
    (he : ∀ x, pairs B y x → ∀ v : Point μ,
      |⟪delta B y x,v⟫| ≤ 2 * mass B y x * ∑ i, ‖fderiv ℝ (γ i) y v‖)
    (v : Point μ) {R : ℝ}
    (hv : B.L.a y * (2 * B.C.H * ∑ i, ‖fderiv ℝ (γ i) y v‖) ≤ R)
    (z : Point κ) (hz : z ∈ B.dirs y) (w : Point κ) (hw : w ∈ B.dirs y)
    (hf : B.L.f (y,z) = B.L.f (y,w)) :
    B.L.a y * |⟪B.vec y z - B.vec y w,toEuclideanLin (B.L.gbar y) v⟫| ≤
      B.C.H⁻¹ * (‖B.L.p (y,z)‖ + ‖B.L.p (y,w)‖) * R := by
  have ha := (Polar.Comparison.radius_data B.C B.L).2.1 y hy
  have hH := zero_lt_one.trans_le B.C.bounds.1
  have hp : pairs B y (concatenate z w) := by
    rw [pairs,unpack_cat]
    exact ⟨hz,hw,hf⟩
  have h := he _ hp v
  simp only [delta,mass,unpack_cat] at h
  rw [inner_sub_left,covector B hy,covector B hy,← inner_sub_left]
  refine (mul_le_mul_of_nonneg_left h ha.le).trans ?_
  rw [mul_assoc B.C.H⁻¹,le_inv_mul_iff₀ hH]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  exact le_of_eq (by ring)

/-- Lemma 5.8 (lem:cap-controls, eq:cap-approximate). The closure is
taken with y and the energy fixed. Undo the positive scaling of p. -/
theorem approximate (hy : y ∈ B.O) (hs : s ∈ Ioo 0 B.radius)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ B.cap ∩ B.dirs y, B.L.f (y,w) = B.F (y,s) ∧
      ‖B.L.q (y,w) - toEuclideanLin (B.L.gbar y) (B.V (y,s))‖ +
        ‖B.L.p (y,w) - B.P (y,s)‖ < ε := by
  have ha := (Polar.Comparison.radius_data B.C B.L).2.1 y (B.base.2.2 hy).1
  have hu : B.L.a y < 1 := (B.L.radius _ (B.base.2.2 hy).1).trans_lt (B.base.2.2 hy).2
  have h := (B.limit_data (y,s) ⟨hy,hs⟩).1
  obtain ⟨_,⟨w,⟨hw,he⟩,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp h (ε/2) (half_pos hε)
  refine ⟨w,hw,he,?_⟩
  rw [dist_comm] at hd
  simp only [Prod.dist_eq,max_lt_iff] at hd
  simp only [dist_eq_norm] at hd
  have hp := hd.2.2
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le,inv_mul_lt_iff₀ ha] at hp
  have h' := hp.trans_le (mul_le_of_le_one_left (half_pos hε).le hu.le)
  exact (add_lt_add hd.2.1 h').trans_eq (add_halves ε)

#print axioms covector
#print axioms level_bound
#print axioms approximate

end DefinableGradient.Bands.Control
