module

public import DefinableGradient.ReturnHeightGraphArea

/-! # Bad radii for all comparison rows -/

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

/-- Lemma 6.6 (nri:height, eq:height-bad). Test the existence of a
nonregular occurrence of a given height on the specified row, with
the radius in the closed radial range. -/
theorem bad_occurrence {i : Fin q}
    (hF : DefHeight C.S A₀
      (singletonCoord ∘ (fun z ↦ row C φ i z.1.1 z.1.2 z.2)))
    (hR : C.S.DefSet ((X₀).symm '' regular C W τ l ρ φ i))
    {ξ : Point C.m} (hξ : ξ ∈ W) {d : ℕ} {v a : Point d → ℝ}
    (hn : 0 < d) (hv : Term v) (ha : Term a) :
    Test C.S (fun x ↦ ∃ s ∈ T₀, v x ∈ radialRange ∧ |row C φ i ξ (v x) s| = a x ∧
      ((ξ,v x),s) ∉ regular C W τ l ρ φ i) := by
  apply exists_real hn
  have hx : Tuple (fun _ : Point (d+1) ↦ ξ) := fun j ↦ Formula.const (ξ j)
  have h := row_test C hF hξ (Nat.succ_pos _) (hv.lift 1) (second d 1 0) (ha.lift 1)
  have h' := triple_test hR (Nat.succ_pos _) hx (hv.lift 1) (second d 1 0)
  apply iff_test (h.conj h'.neg)
  intro x
  exact ⟨fun ⟨⟨hv,hs,he⟩,hr⟩ ↦ ⟨hs,hv,he,hr⟩,
    fun ⟨hs,hv,he,hr⟩ ↦ ⟨⟨hv,hs,he⟩,hr⟩⟩

/-- Lemma 6.6 (nri:height, eq:height-bad). Quantify over all heights
in (b,2b), the finite set of rows and the entire open label interval.
The resulting one-dimensional set of bad radii is definable and Borel. -/
theorem bad_radii (hF : ∀ i, DefHeight C.S A₀
      (singletonCoord ∘ (fun z ↦ row C φ i z.1.1 z.1.2 z.2)))
    (hR : ∀ i, C.S.DefSet ((X₀).symm '' regular C W τ l ρ φ i))
    {ξ : Point C.m} (hξ : ξ ∈ W) (b : ℝ) :
    C.S.DefSet (singletonCoord '' badRadii C W b τ l ρ φ ξ) ∧
    MeasurableSet (badRadii C W b τ l ρ φ ξ) := by
  have h : Test C.S (fun x : Point 1 ↦ x 0 ∈ radialRange ∧ ∀ a ∈ Ioo b (2*b),
      ∃ i, ∃ s ∈ T₀, x 0 ∈ radialRange ∧ |row C φ i ξ (x 0) s| = a ∧
        ((ξ,x 0),s) ∉ regular C W τ l ρ φ i) := by
    refine ((coord 0).inSet C.S (convex_Icc _ _)).conj ?_
    apply all_reals one_pos
    apply both ((second 1 1 0).inSet C.S (convex_Ioo _ _))
    exact Test.ex _ (fun i ↦ bad_occurrence C (hF i) (hR i) hξ
      (Nat.succ_pos _) (first 1 1 0) (second 1 1 0))
  have hd : C.S.DefSet (singletonCoord '' badRadii C W b τ l ρ φ ξ) := by
    apply iff_test (Q := fun x ↦ x ∈ singletonCoord '' badRadii C W b τ l ρ φ ξ) h
    intro x
    constructor
    · rintro ⟨hv,hh⟩
      refine ⟨x 0,⟨hv,?_⟩,?_⟩
      · intro a ha
        obtain ⟨i,s,hs,_,he,hn⟩ := hh a ha
        exact ⟨i,s,hs,he,hn⟩
      ext i
      rw [Fin.fin_one_eq_zero i]
      rfl
    · rintro ⟨v,⟨hv,hh⟩,rfl⟩
      refine ⟨hv,fun a ha ↦ ?_⟩
      obtain ⟨i,s,hs,he,hn⟩ := hh a ha
      exact ⟨i,s,hs,hv,he,hn⟩
  have hi : Function.Injective singletonCoord := Barrier.scalarIsometry.injective
  have hc : Continuous singletonCoord := Barrier.scalarIsometry.continuous
  refine ⟨hd,?_⟩
  rw [← hi.preimage_image (badRadii C W b τ l ρ φ ξ)]
  exact (measurable_from_def hd).preimage hc.measurable

#print axioms bad_occurrence
#print axioms bad_radii

end DefinableGradient.Return.Height
