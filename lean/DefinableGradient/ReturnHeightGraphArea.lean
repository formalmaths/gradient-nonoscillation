module

public import DefinableGradient.ReturnHeightGraphFibers

/-! # Definable and measurable planar domains of the area formula -/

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

variable {i : Fin q}
local notation "R₀" => regular C W τ l ρ φ i
local notation "L₀" => retained C W b τ l ρ φ i
local notation "F₀" => (fun z : (Point C.m × ℝ) × ℝ ↦ row C φ i
  (Prod.fst (Prod.fst z)) (Prod.snd (Prod.fst z)) (Prod.snd z))

/-- Lemma 6.6 (nri:height, eq:height-domain). The two real coordinates
are stored in order, so a formula in these coordinates defines the
corresponding planar set and implies its Borel measurability. -/
theorem plane_set {S : OMinimal} {V : Set (ℝ × ℝ)}
    (h : Test S (fun x : Point 2 ↦ (x 0,x 1) ∈ V)) :
    S.DefSet (coords '' V) ∧ MeasurableSet V := by
  have hd : S.DefSet (coords '' V) := by
    apply iff_test (Q := fun x ↦ x ∈ coords '' V) h
    intro x
    constructor
    · intro hx
      refine ⟨_,hx,?_⟩
      ext i
      fin_cases i <;> rfl
    · rintro ⟨z,hz,rfl⟩
      exact hz
  have hc : Continuous coords := (splitHomeo 1).continuous.comp
    ((Barrier.scalarIsometry.continuous.comp continuous_fst).prodMk continuous_snd)
  have hi : Function.Injective coords :=
    Function.LeftInverse.injective (show Function.LeftInverse (fun z : Point 2 ↦ (z 0,z 1))
      coords from decode_coords)
  exact ⟨hd,(hi.preimage_image V) ▸ (measurable_from_def hd).preimage hc.measurable⟩

/-- Lemma 6.6 (nri:height, eq:height-domain, eq:height-image).
Definability and measurability of both planar sets at the fixed base. -/
theorem area_domains (hF : DefHeight C.S A₀ (singletonCoord ∘ F₀))
    (hL : C.S.DefSet ((X₀).symm '' L₀)) {ξ : Point C.m} (hξ : ξ ∈ W) :
    C.S.DefSet (coords '' discarded C W b τ l ρ φ i ξ) ∧
    MeasurableSet (discarded C W b τ l ρ φ i ξ) ∧
    C.S.DefSet (coords '' heightImage C W b τ l ρ φ i ξ) ∧
    MeasurableSet (heightImage C W b τ l ρ φ i ξ) := by
  have hd := plane_set (V := discarded C W b τ l ρ φ i ξ)
    (discarded_test C hF hL hξ (by decide) (coord 0) (coord 1))
  exact ⟨hd.1,hd.2,plane_set (image_test C hF hL hξ (by decide) (coord 0) (coord 1))⟩

#print axioms plane_set
#print axioms area_domains

end DefinableGradient.Return.Height
