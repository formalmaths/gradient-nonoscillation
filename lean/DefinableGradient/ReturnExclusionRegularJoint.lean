module

public import DefinableGradient.ReturnExclusionRegularBad

/-! # Definability of the joint bad-radius test -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

namespace Regular

open Return Return.Height Return.Central
variable (C : Width) {q : ℕ} {W : Set (Point C.m)}
  {b τ l ρ : ℝ} {φ : (Point C.m × ℝ) × ℝ → Point q}
local notation "T₀" => (Ioo (0 : ℝ) ρ)
local notation "A₀" => (Set.prod (Set.prod W radialRange) T₀)
local notation "X₀" => (tripleSplit C.m)
local notation "Q₀" => (Set.image (ContinuousLinearEquiv.symm X₀) A₀)
local notation "d₀" => (C.m + 1 + 1)

/-- Proposition 6.8 (prop:return, eq:return-regular-set leading to eq:return-retained).
Keep the base variable free in the first-order test in Lemma 6.6.
The graph encodes membership of the base and both scalar ranges. -/
theorem occurrence {i : Fin q}
    (hF : DefHeight C.S A₀
      (singletonCoord ∘ (fun z ↦ Height.row C φ i z.1.1 z.1.2 z.2)))
    (hR : C.S.DefSet ((X₀).symm '' regular C W τ l ρ φ i))
    {d : ℕ} {ξ : Point d → Point C.m} {v a : Point d → ℝ}
    (hn : 0 < d) (hξ : Tuple ξ) (hv : Term v) (ha : Term a) :
    Test C.S (fun x ↦ ∃ s ∈ T₀, ξ x ∈ W ∧ v x ∈ radialRange ∧
      |Height.row C φ i (ξ x) (v x) s| = a x ∧
      ((ξ x, v x), s) ∉ regular C W τ l ρ φ i) := by
  apply exists_real hn
  let F := fun z : (Point C.m × ℝ) × ℝ ↦ Height.row C φ i z.1.1 z.1.2 z.2
  have hf : C.S.DefScalar Q₀ (F ∘ X₀) := height_iff.mp hF
  have h := scalar (abs_def hf) (Nat.succ_pos d) (Nat.succ_pos _)
    (((hξ.lift 1).cat (hv.lift 1).single).cat (second d 1 0).single) (ha.lift 1)
  have h' := triple_test hR (Nat.succ_pos d) (hξ.lift 1) (hv.lift 1) (second d 1 0)
  apply iff_test (h.conj h'.neg)
  intro x
  let u := fstCoord d 1 x
  let s := last d 1 x 0
  let z := ((ξ u, v u), s)
  change (((X₀).symm z ∈ Q₀ ∧ a u = |F (X₀ ((X₀).symm z))|) ∧
    z ∉ regular C W τ l ρ φ i) ↔ _
  rw [encoded_iff, ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨fun ⟨⟨⟨⟨hx, hv⟩, hs⟩, he⟩, hr⟩ ↦ ⟨hs, hx, hv, he.symm, hr⟩,
    fun ⟨hs, hx, hv, he, hr⟩ ↦ ⟨⟨⟨⟨hx, hv⟩, hs⟩, he.symm⟩, hr⟩⟩

/-- Proposition 6.8 (prop:return, eq:return-regular-set leading to eq:return-retained).
Quantify over the whole open height interval and every row index,
then restrict to any definable subdomain of the open base. -/
theorem joint (hF : ∀ i, DefHeight C.S A₀
      (singletonCoord ∘ (fun z ↦ Height.row C φ i z.1.1 z.1.2 z.2)))
    (hR : ∀ i, C.S.DefSet ((X₀).symm '' regular C W τ l ρ φ i))
    {V : Set (Point C.m)} (hd : C.S.DefSet V) (hs : V ⊆ W) (b : ℝ) :
    DefProduct C.S {z | z.1 ∈ V ∧ z.2 ∈ badRadii C W b τ l ρ φ z.1} := by
  have h : Test C.S (fun x : Point (C.m + 1) ↦
      (readPair x).1 ∈ V ∧ (readPair x).2 ∈ radialRange ∧ ∀ a ∈ Ioo b (2*b),
      ∃ i, ∃ s ∈ T₀, (readPair x).1 ∈ W ∧ (readPair x).2 ∈ radialRange ∧
        |Height.row C φ i (readPair x).1 (readPair x).2 s| = a ∧
        (readPair x, s) ∉ regular C W τ l ρ φ i) := by
    have hn := Nat.succ_pos C.m
    refine ((first C.m 1).mem hn C.positiveDim hd).conj
      (((second C.m 1 0).inSet C.S (convex_Icc _ _)).conj ?_)
    apply all_reals hn
    apply both ((second (C.m + 1) 1 0).inSet C.S (convex_Ioo _ _))
    exact Test.ex _ (fun i ↦ occurrence C (hF i) (hR i) (Nat.succ_pos _)
      ((first C.m 1).lift 1) ((second C.m 1 0).lift 1) (second (C.m + 1) 1 0))
  unfold DefProduct
  apply iff_test (Q := fun x ↦ x ∈ Cap.pair '' {z | z.1 ∈ V ∧
    z.2 ∈ badRadii C W b τ l ρ φ z.1}) h
  intro x
  constructor
  · rintro ⟨hx, hv, hh⟩
    refine ⟨readPair x, ⟨hx, hv, ?_⟩, pair_read x⟩
    intro a ha
    obtain ⟨i, s, hst, _, _, he, hn⟩ := hh a ha
    exact ⟨i, s, hst, he, hn⟩
  · rintro ⟨z, ⟨hz, hv, hh⟩, rfl⟩
    rw [read_pair]
    refine ⟨hz, hv, fun a ha ↦ ?_⟩
    obtain ⟨i, s, hst, he, hn⟩ := hh a ha
    exact ⟨i, s, hst, hs hz, hv, he, hn⟩

#print axioms occurrence
#print axioms joint

end DefinableGradient.Polar.Exclusion.Regular
