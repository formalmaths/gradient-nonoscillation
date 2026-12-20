module

public import DefinableGradient.AtlasSignedDef

/-! # Gluing the signed functions over the joint union -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Atlas
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar ExteriorOrder Levels Levels.Choice WithLp
variable (D : CapData) {ν : Point D.C.k × ℝ}

local notation "κ" => D.C.k.val
local notation "μ" => (D.C.m + 1)
local notation "ρ" => (κ + 1 + (μ + 1))
local notation "δ" => (κ + (μ + κ))

local notation "P₀" => (Subtype.mk (κ + 1) (Nat.succ_pos _) : ℕ+)
local notation "M₀" => (Subtype.mk (μ) (Nat.succ_pos _) : ℕ+)
local notation "B₀" => (Point (κ + 1) × Point μ)
local notation "X₀" => (Point (κ + 1) × Point μ × ℝ)

open Levels.BandCells
variable {W : Set (Point (D.C.k.val + 1) × Point (D.C.m + 1))}
  {t : Point (D.C.k.val + 1)}
  {F : Set (Set (Point (D.C.k.val + 1) × Point (D.C.m + 1)))} {A : Lists D}

variable (a : F → Lists D)

/-- Lemma 5.4 (lem:cap-atlas, after eq:cap-cells-ends). The union
of all open bands, with the parameters still present. -/
def active : Set (Point ρ) := ⋃ w : F, ⋃ i, region D w.val (a w) i

/-- Lemma 5.4 (lem:cap-atlas). Both the cell W and its interval
are determined uniquely by an active input. -/
theorem unique_piece (hs : F.Pairwise Disjoint) (ha : ∀ w, Listed D w.val (a w))
    {x : Point ρ} {i j : Σ w : F, Fin (a w).j}
    (hi : x ∈ region D i.1.val (a i.1) i.2) (hj : x ∈ region D j.1.val (a j.1) j.2) :
    i = j := by
  obtain ⟨w,i⟩ := i
  obtain ⟨v,j⟩ := j
  have hw : w = v := by
    apply Subtype.ext
    by_contra h
    exact Set.disjoint_left.mp (hs w.property v.property h) hi.1 hj.1
  subst v
  exact congrArg (Sigma.mk w) (index_unique D (ha w) hi hj)

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-increment and eq:cap-span).
Glue one of the two signed expressions across the finite disjoint
family. Its graph on the union is exactly the union of its graphs. -/
theorem glue [Finite F] (hs : F.Pairwise Disjoint) (ha : ∀ w, Listed D w.val (a w))
    (f : (A : Lists D) → Fin A.j → Point ρ → ℝ)
    (hf : ∀ w i, D.C.S.DefScalar (region D w.val (a w) i) (f (a w) i)) :
    ∃ g : Point ρ → ℝ, D.C.S.DefScalar (active D a) g ∧
      ∀ w i, EqOn g (f (a w) i) (region D w.val (a w) i) := by
  classical
  let I := Σ w : F, Fin (a w).j
  let R := fun i : I ↦ region D i.1.val (a i.1) i.2
  have hm (x) (hx : x ∈ active D a) : ∃ i : I, x ∈ R i := by
    obtain ⟨w,hw⟩ := mem_iUnion.mp hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hw
    exact ⟨⟨w,i⟩,hi⟩
  let g := fun x ↦ if h : x ∈ active D a then
    let i := (hm x h).choose
    f (a i.1) i.2 x else 0
  have he (i : I) (x) (hx : x ∈ R i) : g x = f (a i.1) i.2 x := by
    have h : x ∈ active D a := mem_iUnion.mpr ⟨i.1,mem_iUnion.mpr ⟨i.2,hx⟩⟩
    have he := unique_piece D a hs ha (hm x h).choose_spec hx
    simp only [g,dite_eq_left h]
    exact congrArg (fun j : I ↦ f (a j.1) j.2 x) he
  refine ⟨g,?_,fun w i _ hx ↦ he ⟨w,i⟩ _ hx⟩
  apply iff_test (Test.ex (fun i : I ↦ fun z ↦ z ∈
    (fun x ↦ concatenate x (singletonCoord (f (a i.1) i.2 x))) '' R i)
    (fun i ↦ hf i.1 i.2))
  intro z
  constructor
  · rintro ⟨i,x,hx,rfl⟩
    exact ⟨x,mem_iUnion.mpr ⟨i.1,mem_iUnion.mpr ⟨i.2,hx⟩⟩,
      by simp only [Function.comp_apply,he i x hx]⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := hm x hx
    exact ⟨i,x,hi,by simp only [Function.comp_apply,he i x hi]⟩

/-- Lemma 5.4 (lem:cap-atlas). Joint definability of the region
before dividing by the span. -/
theorem active_def [Finite F] (ha : ∀ w, Listed D w.val (a w)) :
    D.C.S.DefSet (active D a) := by
  apply iff_test (Test.ex (fun w : F ↦ fun x ↦ ∃ i, x ∈ region D w.val (a w) i)
    (fun w ↦ Test.ex _ (region_def D (ha w))))
  intro x
  exact ⟨fun ⟨w,i,h⟩ ↦ mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨i,h⟩⟩,
    fun h ↦ let ⟨w,hw⟩ := mem_iUnion.mp h; ⟨w,mem_iUnion.mp hw⟩⟩

#print axioms active
#print axioms unique_piece
#print axioms glue
#print axioms active_def

end DefinableGradient.Bands.Atlas
