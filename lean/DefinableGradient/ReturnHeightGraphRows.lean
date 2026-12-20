module

public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import DefinableGradient.ReturnHeightGraphCoordinates

/-! # Definable rows and their derivative costs -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Height
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands
open WithLp Central

variable (C : Width) {q : ℕ} {W : Set (Point C.m)} {O : Set (Point C.m × ℝ)}
  {b τ l ρ : ℝ} {φ : (Point C.m × ℝ) × ℝ → Point q}
local notation "T₀" => (Ioo (0 : ℝ) ρ)
local notation "A₀" => (Set.prod (Set.prod W radialRange) T₀)
local notation "X₀" => (tripleSplit C.m)
local notation "Q₀" => (Set.image (ContinuousLinearEquiv.symm X₀) A₀)
local notation "d₀" => (C.m + 1 + 1)

/-- Lemma 6.6 (nri:height, eq:height-partials). At fixed base and label
the radial derivative picks up the factor a(ξ). -/
theorem radial_change (i : Fin q) (ξ : Point C.m) (v s : ℝ) :
    deriv (fun t ↦ row C φ i ξ t s) v =
      C.a ξ * deriv (fun r ↦ φ ((ξ,r),s) i) (v * C.a ξ) := by
  have h := deriv_comp_mul_left (C.a ξ) (fun r ↦ φ ((ξ,r),s) i) v
  simp only [smul_eq_mul,mul_comm (C.a ξ)] at h
  exact h.trans (mul_comm _ _)

/-- Lemma 6.6 (nri:height, eq:height-regular and eq:height-retain).
The pulled-back row and the three nonnegative costs used by the tests
are definable on the full product including its two radial endpoints. -/
theorem row_graphs (hq : 0 < q) (hw : W ∈ C.family)
    (ho : IsOpen O) (hy : MapsTo (physical C) (W ×ˢ radialRange) O)
    (hc : ContDiffOn ℝ 1 φ (O ×ˢ T₀)) (hd : DefHeight C.S (O ×ˢ T₀) φ)
    (i : Fin q) :
    DefHeight C.S A₀ (singletonCoord ∘ (fun z ↦ row C φ i z.1.1 z.1.2 z.2)) ∧
    C.S.DefScalar Q₀ (fun x ↦ |deriv (row C φ i (X₀ x).1.1 (X₀ x).1.2) (X₀ x).2|) ∧
    C.S.DefScalar Q₀ (fun x ↦ |deriv (fun t ↦ row C φ i (X₀ x).1.1 t (X₀ x).2)
      (X₀ x).1.2|) ∧
    C.S.DefScalar Q₀ (fun x ↦ (X₀ x).1.2 * C.a (X₀ x).1.1 * dual C (X₀ x).1.1
      (heightGradient (fun z ↦ φ z i) (physical C (X₀ x).1) (X₀ x).2)) := by
  let f := fun z ↦ φ z i
  have hf : DefHeight C.S (O ×ˢ T₀) (singletonCoord ∘ f) :=
    height_iff.mpr (RankAux.coord_def (Nat.succ_pos _) hq (height_iff.mp hd) i)
  obtain ⟨hr,hs,hg⟩ := physical_derivatives C.positiveDim (ho.prod isOpen_Ioo)
    (contDiffOn_euclidean.mp hc i) hf
  obtain ⟨hx,hm,ha,hva⟩ := parameter_maps C (ρ := ρ) hw
  refine ⟨physical_pull C hw hy hf,abs_def (height_iff.mp (physical_pull C hw hy hs)),?_,?_⟩
  · simp_rw [radial_change]
    have h : C.S.DefScalar Q₀ (fun x ↦ deriv (fun r ↦ φ (((X₀ x).1.1,r),(X₀ x).2) i)
        ((X₀ x).1.2 * C.a (X₀ x).1.1)) :=
      height_iff.mp (physical_pull C hw hy hr)
    exact abs_def (Barrier.NoReturn.mul_def ha h)
  · exact Barrier.NoReturn.mul_def hva (dual_def C (Nat.succ_pos _) hx hm
      (height_iff.mp (physical_pull C hw hy hg)))

#print axioms radial_change
#print axioms row_graphs

end DefinableGradient.Return.Height
