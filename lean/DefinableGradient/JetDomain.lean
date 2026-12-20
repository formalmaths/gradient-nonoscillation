module

public import DefinableGradient.JetCoordinates

/-! # Family and energy in the parameter space -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ProfileJet
open Matrix OMinimal Formula Minimum WithLp

variable (C : Disk)

/-- Lemma 3.15 (lem:disk-jet), the set 𝓑 of roots at the specified scale. -/
def roots (y : Point C.m) (r : ℝ) (p : Point C.m) (z : Point C.k) :=
  {v ∈ C.U | ‖v - y‖ < r ∧ C.𝓡 (y, r, p, z, v) = 0}

/-- Lemma 3.15 (lem:disk-jet, eq:disk:parameter), the parameter set 𝓐. -/
def parameters := {ν ∈ C.𝓥 | (C.Du ν).det ≠ 0 ∧
    roots C ν.1 ν.2.1 ν.2.2.1 ν.2.2.2.1 = {ν.2.2.2.2}}

/-- Lemma 3.15 (lem:disk-jet), Y as a function of the jet. -/
def placement (ν : Jet C.m C.k) : Point (dim C.m C.k) :=
  C.P ν.2.2.2.2 + ν.2.1 • toEuclideanLin (C.N ν.2.2.2.2) ν.2.2.2.1

/-- Lemma 3.15 (lem:disk-jet), the set 𝓔. -/
def valid := parameters C ∩ placement C ⁻¹' C.Ω

/-- Lemma 3.15 (lem:disk-jet), f on the open preimage of Ω in 𝓥. -/
def profile := C.F ∘ placement C

/-- Lemma 3.15 (lem:disk-jet), openness of the full parameter domain. -/
theorem open_parameters : IsOpen C.𝓥 := by
  rw [C.jetDomain]
  exact C.base.1.prod (isOpen_Ioi.prod (isOpen_univ.prod (isOpen_univ.prod C.base.1)))

/-- Lemma 3.15 (lem:disk-jet), the expanded pair of equations in
independent variables. -/
theorem equations {ν} (hν : ν ∈ C.𝓥) :
    let y := ν.1
    let r := ν.2.1
    let p := ν.2.2.1
    let z := ν.2.2.2.1
    let u := ν.2.2.2.2
    let w := C.𝓦 ν
    w = r⁻¹ • (C.P u - C.P y) ∧
    C.𝓡 ν = chartAction (jacobian C.P y)ᵀ (chartAction ((C.M ∘ C.P) y) w) -
      ((2 : ℝ)⁻¹ * (1 - ‖z‖ ^ 2 - ⟪w, chartAction ((C.M ∘ C.P) y) w⟫)) • p := by
  rcases ν with ⟨y,r,p,z,u⟩
  obtain ⟨hw,hg,hr⟩ := C.jet _ _ _ _ _ hν
  have hy : y ∈ C.U := by rw [C.jetDomain] at hν; exact hν.1
  rw [hg,C.frozen hy,rectangular_action] at hr
  exact ⟨hw,hr⟩

#print axioms roots
#print axioms parameters
#print axioms placement
#print axioms valid
#print axioms profile
#print axioms open_parameters
#print axioms equations

end DefinableGradient.NormalChart.ProfileJet
