module

public import DefinableGradient.ReturnExclusionRootIndependent
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), the retained center and the actual visit coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Bands Return Levels.Choice Levels.EnergyBands
local notation "𝔸" => Icc (1 / 2 : ℝ) 1
local notation "𝕍" => Icc (3 / 5 : ℝ) (9 / 10)
variable (A : Anchored)
    {W₆ W₇ W₈ : Set (Point A.m)} {g : Point A.m × ℝ → Point A.m × ℝ}

/-- Proposition 6.8 (prop:return), eq:return-independent. All
annular directions have norm at most one and belong to the disk. -/
theorem annular_mem {r : ℝ} (hr : r ∈ 𝔸) {z : Point A.k} (hz : ‖z‖ = 1) :
    r • z ∈ A.D := by
  rw [A.disk,Metric.mem_ball,dist_zero_right,norm_smul,hz,mul_one,
    Real.norm_of_nonneg (by linarith [hr.1])]
  linarith [hr.2,A.hK]

#print axioms annular_mem

/-- Proposition 6.8 (prop:return), after eq:return-retained. Apply
the inverse estimate once with the test W₉, then choose one base
point in its intersection with W₉. Injectivity identifies the
center for every height of the inner annulus. -/
theorem retained_center {W₉ : Set (Point A.m)}
    (h₉ : W₉ ∈ A.family) (hs : W₉ ⊆ W₈)
    (hg : ∀ x ∈ W₈, ∀ v ∈ 𝕍, ∀ z : Point A.k, ‖z‖ = 1 →
      A.θ ((g (x,v)).1,(g (x,v)).2 • z) = (x,(v * A.a x) • z))
    (hm : MapsTo g (W₈ ×ˢ 𝕍) (A.W ×ˢ 𝔸)) :
    ∃ x ∈ W₉, ∀ v ∈ 𝕍, (g (x,v)).1 ∈ W₉ := by
  obtain ⟨V,hV,htr⟩ := (inverted A).2 W₉ h₉ (1/2) (by constructor <;> norm_num)
  obtain ⟨x,hx,hx'⟩ := A.complete_family.member_nonempty (A.complete_family.inter_mem h₉ hV)
  refine ⟨x,hx,?_⟩
  intro v hv
  have he := Foot.axis_norm A.toDisk
  have hball : v • A.e ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,he,mul_one,
      Real.norm_of_nonneg (by linarith [hv.1])]
    linarith [hv.2]
  have h := (htr x hx' _ hball).2
  have hp : g (x,v) ∈ A.W ×ˢ 𝔸 := hm ⟨hs hx,hv⟩
  have hd : ((g (x,v)).1,(g (x,v)).2 • A.e) ∈ A.W ×ˢ A.D :=
    ⟨hp.1,annular_mem A hp.2 he⟩
  rw [smul_smul,mul_comm (A.a x),← hg x (hs hx) v hv A.e he,A.inverse.1 hd] at h
  exact h.1

#print axioms retained_center

/-- Proposition 6.8 (prop:return), after eq:return-contacts. The
transverse vector is the positive physical radius times its unit
direction. Compare θ at that direction with the actual visit and
use injectivity to recover the center. -/
theorem actual_center (D : DiskVisits) {W₈ : Set (Point D.m)}
    {g : Point D.m × ℝ → Point D.m × ℝ}
    (hg : ∀ x ∈ W₈, ∀ v ∈ 𝕍, ∀ z : Point D.k, ‖z‖ = 1 →
      D.θ ((g (x,v)).1,(g (x,v)).2 • z) = (x,(v * D.a x) • z))
    (hm : MapsTo g (W₈ ×ˢ 𝕍) (D.W ×ˢ 𝔸))
    {t : ℝ} (ht : t ∈ D.Ldisk) (hB : D.B t ∈ W₈) (hu : ‖profile D.toWidth t‖ ∈ 𝕍) :
    (g (D.B t, ‖profile D.toWidth t‖)).1 = D.y t := by
  rw [D.inDisk] at ht
  let v := ‖profile D.toWidth t‖
  have hj := (disk_open D).2.1 ht.1
  have hp := D.width.2.1 _ (D.tube.1 (D.coords t hj).1).1
  have he : v * D.a (D.B t) = D.ρ t := by
    unfold v
    rw [time_profile D hj,mul_comm,mul_inv_cancel_left₀ hp.ne']
  have hr : 0 < D.ρ t := he ▸ mul_pos (show 0 < v from lt_of_lt_of_le (by norm_num) hu.1) hp
  let z := (D.ρ t)⁻¹ • D.n t
  have hz : ‖z‖ = 1 := by
    rw [show z = _ from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,
      ← (D.radii.2.2 t hj).2,inv_mul_cancel₀ hr.ne']
  have h := hg _ hB v hu z hz
  rw [he,show D.ρ t • z = D.n t from smul_inv_smul₀ hr.ne' _] at h
  have hmem : g (D.B t,v) ∈ D.W ×ˢ 𝔸 := hm ⟨hB,hu⟩
  have hd : ((g (D.B t,v)).1,(g (D.B t,v)).2 • z) ∈ D.W ×ˢ D.D :=
    ⟨hmem.1,annular_mem D.toAnchored hmem.2 hz⟩
  have hy := (D.coordinates t ht.1).1
  obtain ⟨_,hb,hn,_⟩ := disk_identities D t ht.1
  exact congrArg Prod.fst (D.inj.1 hd hy (by rw [h,(D.lift.2.2 _ hy.1 _ hy.2).2,hb,hn]))

#print axioms actual_center

end DefinableGradient.Polar.Exclusion
