module

public import DefinableGradient.AtlasDecomposition
public import DefinableGradient.RowsRank

/-! # The finite cap family and the uniform number of labels -/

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

/-- Lemma 5.4 (lem:cap-atlas). Every parameter section of a W is
definable, including empty sections. -/
theorem base_def (h : Listed D W A) (t : Point (κ + 1)) : D.C.S.DefSet (base D W t) :=
  slice_def (p := P₀) (m := M₀) (small D.C).1.2.1 h.2.1 t

/-- Lemma 5.4 (lem:cap-atlas, after eq:cap-unit). The finite union
belongs to the complete family because of the dimension bound, hence
some open member of the decomposition is retained. -/
theorem retained {t : Point (κ + 1)} (hf : F.Finite) (hd : ∀ W ∈ F, D.C.S.DefSet (base D W t))
    (hs : dimension (smallDomain D.C \ ⋃ W ∈ F, base D W t) < ((μ : ℕ) : EReal)) :
    ∃ W ∈ F, base D W t ∈ D.C.polarFamily := by
  have : Finite F := hf.to_subtype
  let U := ⋃ W ∈ F, base D W t
  have hU : D.C.S.DefSet U := by
    apply iff_test (Test.ex (fun i : F ↦ fun y ↦ y ∈ base D i.val t)
      (fun i ↦ hd _ i.property))
    intro y
    exact ⟨fun ⟨i,h⟩ ↦ mem_iUnion₂.mpr ⟨_,i.property,h⟩,
      fun h ↦ let ⟨_,hi,h'⟩ := mem_iUnion₂.mp h; ⟨⟨_,hi⟩,h'⟩⟩
  have sub : U ⊆ smallDomain D.C := iUnion₂_subset fun _ _ _ hy ↦ hy.1
  have ht := ExteriorOrder.complete D.C
  have hT := (ht.choice U sub hU).resolve_right fun hc ↦ hs.ne (ht.full _ hc)
  obtain ⟨i,hi⟩ := Rows.finite_case ht hT (A := fun i : F ↦ base D i.val t)
    (fun _ _ hy ↦ hy.1) (fun i ↦ hd _ i.property) (by
      intro y hy
      obtain ⟨W,hw,h⟩ := mem_iUnion₂.mp hy
      exact ⟨⟨W,hw⟩,h⟩)
  exact ⟨_,i.property,hi.1⟩

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-intervals). Choose the arrays and
take one plus the maximum of j+l before specializing any cap. -/
theorem family_data :
    ∃ (F : Set (Set B₀)) (A : F → Lists D) (N : ℕ+),
      F.Finite ∧ F.Nonempty ∧ F.Pairwise Disjoint ∧
      (∀ i : F, Listed D i.val (A i) ∧ (A i).j + (A i).l ≤ N.val) ∧
      ∀ t, readPair t ∈ D.parameters → ∃ i : F, base D i.val t ∈ D.C.polarFamily := by
  classical
  obtain ⟨F,hF,hsep,hsmall,h⟩ := decomposition D
  choose A hA using fun i : F ↦ h _ i.property
  have hr (t) (ht : readPair t ∈ D.parameters) : ∃ i : F, base D i.val t ∈ D.C.polarFamily := by
    obtain ⟨W,hw,hm⟩ := retained D hF (fun W hw ↦ base_def D (hA ⟨W,hw⟩) t) (hsmall t ht)
    exact ⟨⟨W,hw⟩,hm⟩
  obtain ⟨i,_⟩ := hr (Cap.pair (D.center,D.radius)) (by
    rw [read_pair]; exact ⟨D.unit,D.size⟩)
  let _ := hF.fintype
  let f := fun i : F ↦ (A i).j + (A i).l
  let N := Finset.univ.sup f
  refine ⟨F,A,⟨N+1,Nat.succ_pos _⟩,hF,⟨_,i.property⟩,hsep,fun j ↦ ⟨hA j,?_⟩,hr⟩
  exact (Finset.le_sup (f := f) (Finset.mem_univ j)).trans (Nat.le_succ N)

#print axioms base_def
#print axioms retained
#print axioms family_data

end DefinableGradient.Bands.Atlas
