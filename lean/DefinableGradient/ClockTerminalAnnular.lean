module

public import DefinableGradient.ClockTerminalCluster
public import DefinableGradient.IncidenceOriginal
import Mathlib.Tactic.Linarith

/-! # Annular incidence for the lifted trajectory with clock rate one -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations.Clock
open Matrix AbsolutelyContinuousOnInterval

variable (C : Clock) {z : ℝ} {d b : ℝ} {τ : ℝ → ℝ} {y : ℝ → Point C.n}
local notation "J₀" => oriented C.I z
local notation "P₀" => Set.inter (oriented C.I z) (Ioi d)
local notation "K₀" => interior (τ '' P₀)
local notation "O₀" => Set.inter K₀ (Ioi (τ b))

/-- Corollary 8.2 (nri:clocks).
Apply Proposition 7.3(i,ii) on the open interval K to the lifted path.
Its clock runs forward, so the singleton orientation is +1, the potential
is G = zF, the threshold is τ(b), and the annular data are those of z. -/
theorem lifted_annular (hz : z ∈ C.Z) (hK : Convex ℝ K₀) (hτb : τ b ∈ K₀)
    (hy : MapsTo y K₀ C.U)
    (hc : ContDiffOn ℝ 1 y K₀) (hder : ∀ u ∈ K₀, HasDerivAt y (z • C.X (y u)) u)
    (hlift : (∀ u ∈ O₀, y u - C.p z ∈ chartDomain C.n (C.v z)) ∧
      LowerLimitZero O₀ 1 (fun u ↦ ‖y u - C.p z‖ ^ C.v z))
    (A : Set (Point C.n)) (ha : A ⊆ C.U) (hA : C.S.DefSet A) :
    RightLimitZero O₀ (fun u ↦ ‖y u - C.p z‖ ^ C.v z) ∧
      ∃ f ∈ O₀, ∃ e ∈ ({0, 1} : Set ℕ), ∀ u ∈ O₀ ∩ Ici f, Blocks.hit y A u = e := by
  have ho : IsOpen K₀ := isOpen_interior
  have ho' : OrientedTail (interior K₀) 1 (τ b) = O₀ := by
    rw [OrientedTail, ho.interior_eq]
    simp only [one_mul, Set.image_id']
    rfl
  obtain ⟨hv, _, hL, hε, hβ⟩ := C.parameters z hz
  obtain ⟨hcont, hdef, hmetric, hann⟩ := C.charts z hz
  let end₁ : AnnularEnd C.S (n := C.n) C.U C.M (interior K₀) y 1 := {
    p := C.p z
    v := C.v z
    hv := hv
    T := τ b
    hT := by rwa [ho.interior_eq]
    L := C.L z
    ε := C.ε z
    β := C.β z
    hL := hL
    hε := hε
    hβ := hβ
    φ := phi (C.v z)
    Q := chartQ (C.v z)
    chartRange := ambient_chart_range (n := C.n) _
    chart := fun _ _ ↦ ⟨rfl, rfl⟩
    N := C.N z
    cont := hcont
    defN := hdef
    metric := hmetric
    annular := hann
    conformal := fun w hw hne hu ↦ C.normalize z hz w
      ⟨⟨⟨Or.inr hne, hw⟩, hu⟩, hne⟩
    inChart := by
      rw [ho']
      intro u hu
      rw [one_mul]
      exact hlift.1 u hu
    cluster := by
      rw [ho']
      simpa only [one_mul] using hlift.2
  }
  let D : ∀ ζ : ({1} : Set ℝ), AnnularEnd C.S (n := C.n) C.U C.M (interior K₀) y ζ.val :=
    fun ζ ↦ (mem_singleton_iff.mp ζ.property).symm ▸ end₁
  have hsign : ∀ ζ ∈ ({1} : Set ℝ), IsSign ζ := by
    rintro ζ hζ
    exact Or.inr (mem_singleton_iff.mp hζ)
  obtain ⟨hg, hdg, _, hfield⟩ := C.scaled_potential hz
  have hflow : ∀ u ∈ interior K₀,
      HasDerivAt y (-metricGradient C.M (fun w ↦ z * C.F w) (y u)) u := by
    intro u hu
    have hu' := interior_subset hu
    rw [← hfield _ (hy hu')]
    exact hder u hu'
  have h := annular_original C.S C.n C.U C.hU.1 C.hU.2 (fun w ↦ z * C.F w)
    hg hdg A ha hA C.M C.hM.1 C.hM.2 K₀ hK y hc hy hflow {1}
    (singleton_nonempty _) hsign D
  have hlim : RightLimitZero (OrientedTail (interior K₀) 1 (τ b))
      (fun u ↦ ‖y (1 * u) - C.p z‖ ^ C.v z) := h.1 ⟨1, rfl⟩
  have hhit : ∃ f ∈ OrientedTail (interior K₀) 1 (τ b), ∃ e ∈ ({0, 1} : Set ℕ),
      ∀ u ∈ OrientedTail (interior K₀) 1 (τ b) ∩ Ici f, Blocks.hit y A (1 * u) = e :=
    h.2.1 ⟨1, rfl⟩
  simpa only [ho', one_mul] using And.intro hlim hhit

#print axioms lifted_annular

end DefinableGradient.Observations.Clock
