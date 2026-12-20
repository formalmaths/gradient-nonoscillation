module

public import DefinableGradient.ReturnExclusionField
public import DefinableGradient.JetRow
public import DefinableGradient.InverseGraph
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), the parameterized radial root equation -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data)

/-- Proposition 6.8 (prop:return), the independent parameters π in
eq:return-root, retaining the strict positivity of the scale. -/
def rootParameters : Set (Point C.m × ℝ × Point C.m) :=
  C.U ×ˢ Ioi (0 : ℝ) ×ˢ univ

/-- Proposition 6.8 (prop:return), the scaled chord in eq:return-root. -/
def rootChord (π : Point C.m × ℝ × Point C.m) (x : Point C.m) :=
  π.2.1⁻¹ • (C.P x - C.P π.1)

/-- Proposition 6.8 (prop:return), the vector r in eq:return-root,
with the coefficient two on the transposed derivative term. -/
def rootResidual (π : Point C.m × ℝ × Point C.m) (R : ℝ) (x : Point C.m) :=
  let d := rootChord C π x
  let u := toEuclideanLin (C.M (C.P π.1)) d
  (2 : ℝ) • toEuclideanLin (jacobian C.P π.1)ᵀ u - (1 - R^2 - ⟪d,u⟫) • π.2.2

/-- Proposition 6.8 (prop:return), all roots inside the strict width ball. -/
def rootSet (π : Point C.m × ℝ × Point C.m) (R : ℝ) :=
  {x ∈ C.U | ‖x - π.1‖ < π.2.1 ∧ rootResidual C π R x = 0}

/-- Proposition 6.8 (prop:return), the positive radii with exactly one root. -/
def uniqueRadii (π : Point C.m × ℝ × Point C.m) :=
  {R ∈ Ioi (0 : ℝ) | (rootSet C π R).encard = 1}

/-- Proposition 6.8 (prop:return), the value of Y at a unique radius.
The value outside the specified radius domain is unused. -/
def rootPoint (π : Point C.m × ℝ × Point C.m) (R : ℝ) : Point (C.m + 1) := by
  classical
  exact if h : R ∈ uniqueRadii C π then
    concatenate (encard_eq_one.mp h.2).choose (singletonCoord (π.2.1 * R)) else 0

/-- Proposition 6.8 (prop:return), 𝖷, the graph in the original
variable order, with both parameter and radius domains enforced. -/
def rootGraph :=
  {z : (Point C.m × ℝ × Point C.m) × ℝ × Point (C.m + 1) |
    z.1 ∈ rootParameters C ∧ z.2.1 ∈ uniqueRadii C z.1 ∧ z.2.2 = rootPoint C z.1 z.2.1}

#print axioms rootParameters
#print axioms rootChord
#print axioms rootResidual
#print axioms rootSet
#print axioms uniqueRadii
#print axioms rootPoint
#print axioms rootGraph

variable {π : Point C.m × ℝ × Point C.m} {R : ℝ} {x : Point C.m}

/-- Proposition 6.8 (prop:return), the value of Y for every member
of the singleton root set. -/
theorem root_value (hr : R ∈ uniqueRadii C π) (hx : x ∈ rootSet C π R) :
    rootPoint C π R = concatenate x (singletonCoord (π.2.1 * R)) := by
  unfold rootPoint
  rw [dite_eq_left hr]
  rw [(encard_eq_one.mp hr.2).choose_spec] at hx
  rw [mem_singleton_iff.mp hx]

#print axioms root_value

/-- Proposition 6.8 (prop:return), the radial placement belongs to
the positive cylinder whenever its parameters and radius are admissible. -/
theorem root_mem (hπ : π ∈ rootParameters C) (hr : R ∈ uniqueRadii C π) :
    rootPoint C π R ∈ C.polarDomain := by
  obtain ⟨y,hy⟩ := encard_eq_one.mp hr.2
  have hu : y ∈ rootSet C π R := by rw [hy]; exact mem_singleton _
  rw [root_value C hr hu]
  exact ⟨(fstCoord_concat _ _).symm ▸ hu.1,by
    rw [show concatenate y (singletonCoord (π.2.1 * R)) (Fin.last C.m) = π.2.1 * R from
      Fin.append_right _ _ (0 : Fin 1)]
    exact mul_pos hπ.2.1 hr.1⟩

#print axioms root_mem

/-- Proposition 6.8 (prop:return), the singleton description of the
graph used in the definability argument following eq:return-row-graph. -/
theorem root_iff {Y : Point (C.m + 1)} :
    (R ∈ uniqueRadii C π ∧ Y = rootPoint C π R) ↔
      (0 < R ∧ rootSet C π R = {fstCoord C.m 1 Y} ∧ Y (Fin.last C.m) = π.2.1 * R) := by
  constructor
  · rintro ⟨hr,rfl⟩
    obtain ⟨y,hy⟩ := encard_eq_one.mp hr.2
    have hu : y ∈ rootSet C π R := by rw [hy]; exact mem_singleton _
    rw [root_value C hr hu,fstCoord_concat]
    exact ⟨hr.1,hy,Fin.append_right _ _ (0 : Fin 1)⟩
  · rintro ⟨h,h₁,h₂⟩
    have hr : R ∈ uniqueRadii C π := ⟨h,encard_eq_one.mpr ⟨_,h₁⟩⟩
    have hu : fstCoord C.m 1 Y ∈ rootSet C π R := by rw [h₁]; exact mem_singleton _
    refine ⟨hr,?_⟩
    rw [root_value C hr hu,← h₂]
    exact ((splitHomeo C.m).apply_symm_apply Y).symm

#print axioms root_iff

end DefinableGradient.Polar.Exclusion

