module

public import DefinableGradient.ReturnExclusionRootCovered
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), attained energies in the closed disk -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data)

open Bands
local notation "𝔸" => Icc (1 / 2 : ℝ) 1

/-- Proposition 6.8 (prop:return), eq:return-disk-range. Energies in
the physical domain reached on a fiber of the closed unit disk. -/
def diskRange (N : Normal) (θ : Point N.m × Point N.k → Point N.m × Point N.k)
    (x : Point N.m) : Set ℝ :=
  {E | ∃ z ∈ Metric.closedBall (0 : Point N.k) 1,
    N.Φ (θ (x,z)) ∈ N.Ω ∧ N.F (N.Φ (θ (x,z))) = E}

#print axioms diskRange

/-- Proposition 6.8 (prop:return), eq:return-disk-range. The range
in the work conclusion of Lemma 6.5 is precisely the set defined
using Φ and θ here, including points on the boundary. -/
theorem disk_range_eq (A : DiskVisits) (hk : A.K = 1)
    {x : Point A.m} (hx : x ∈ A.W) :
    diskRange A.toNormal A.θ x =
      {E | ∃ z ∈ A.Sdisk, (x,z) ∈ A.𝓞 ∧ A.H (x,z) = E} := by
  rw [A.closedDisk,hk]
  have h (z : Point A.k) (hz : z ∈ Metric.closedBall 0 1) : (x,z) ∈ A.W ×ˢ A.D := by
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    rw [A.disk,hk,mem_prod,Metric.mem_ball,dist_zero_right]
    exact ⟨hx,by linarith⟩
  ext E
  constructor
  · rintro ⟨z,hz,hΩ,he⟩
    have hθ : A.Λ (x,z) = A.Φ (A.θ (x,z)) := A.physical (h z hz)
    have hm : (x,z) ∈ A.𝓞 := by
      rw [A.admissible]
      exact ⟨h z hz,by rw [mem_preimage,hθ]; exact hΩ⟩
    exact ⟨z,hz,hm,(A.energy hm).trans ((congrArg A.F hθ).trans he)⟩
  · rintro ⟨z,hz,hm,he⟩
    have hθ : A.Λ (x,z) = A.Φ (A.θ (x,z)) := A.physical (h z hz)
    refine ⟨z,hz,?_,(congrArg A.F hθ.symm).trans ((A.energy hm).symm.trans he)⟩
    rw [A.admissible] at hm
    rw [← hθ]
    exact hm.2

#print axioms disk_range_eq

variable (D : CapData) {ν : Point D.C.k × ℝ}
    {O : Set (Point (D.C.m + 1))} {W : Set (Point D.C.m)}
    {θ : Point D.C.m × Point D.C.k → Point D.C.m × Point D.C.k}
    {ζ : Point D.C.m × ℝ → Point (D.C.m + 1)} {b : Point D.C.m × ℝ → Point D.C.m}
    {a E₁ E₂ : Point D.C.m → ℝ} {I : Point (D.C.m + 1) → Set ℝ}

/-- Proposition 6.8 (prop:return), eq:return-attained. For an energy
realized in the cap at the placed polar point, use Rz as the point
in the disk. The slice and root identities give the same physical
point and potential. -/
theorem annulus_attained
    (hcov : ∀ x ∈ W, ∀ R ∈ 𝔸, ζ (x, R) ∈ O ∧ Icc (E₁ x) (E₂ x) ⊆ I (ζ (x, R)) ∧
      I (ζ (x, R)) ⊆ D.energies (D.capAt ν) (ζ (x, R)))
    (hζ : ∀ x ∈ W, ∀ R ∈ 𝔸, ζ (x, R) = Cap.pair (b (x, R), R * a x))
    (hθ : ∀ x ∈ W, ∀ R ∈ 𝔸, ∀ z : Point D.C.k, ‖z‖ = 1 →
      θ (x,R • z) = (b (x, R),(R * a x) • z)) :
    ∀ x ∈ W, ∀ R ∈ 𝔸, ζ (x, R) ∈ O ∧
      Icc (E₁ x) (E₂ x) ⊆ D.energies (D.capAt ν) (ζ (x, R)) ∧
      D.energies (D.capAt ν) (ζ (x, R)) ⊆ diskRange D.C.toNormal θ x := by
  intro x hx R hR
  obtain ⟨ho,hs,hi⟩ := hcov x hx R hR
  refine ⟨ho,hs.trans hi,?_⟩
  rintro E ⟨z,⟨hcap,hd⟩,he⟩
  let y := ζ (x, R)
  have hmem : (y,z) ∈ disk D.C := hd.1
  have hdom : (fstCoord D.C.m 1 y,y (Fin.last D.C.m) • z) ∈ D.C.T ∩ D.C.Φ ⁻¹' D.C.Ω :=
    hmem.2
  have hcoord : θ (x,R • z) = (fstCoord D.C.m 1 y,y (Fin.last D.C.m) • z) := by
    have hrad : y (Fin.last D.C.m) = R * a x := by
      rw [show y = _ from hζ x hx R hR]
      exact Fin.append_right _ _ (0 : Fin 1)
    rw [hθ x hx R hR z hcap.1,hrad,show y = _ from hζ x hx R hR,Cap.pair,fstCoord_concat]
  refine ⟨R • z,?_,?_,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right,norm_smul,hcap.1,mul_one,
      Real.norm_of_nonneg (by linarith [hR.1])]
    exact hR.2
  · rw [hcoord]
    exact hdom.2
  · have hf := D.L.potential (y,z) hmem
    dsimp only at hf
    rw [D.L.radius y hmem.1] at hf
    rw [hcoord]
    exact hf.symm.trans he

#print axioms annulus_attained

end DefinableGradient.Polar.Exclusion
