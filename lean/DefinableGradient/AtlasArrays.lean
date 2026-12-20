module

public import DefinableGradient.AtlasPieces

/-! # Joint array graphs and open energy intervals -/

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

/-- Lemma 5.4 (lem:cap-atlas). Read an array on a joint region or
a fixed-parameter section. The target dimension can be zero. -/
theorem array_over {n r : ℕ} (hn : 0 < n) {a : B₀ → Point r}
    (hd : arrayGraph D W a) {p : Point n → B₀} (hp : Tuple (joint ∘ p)) :
    D.C.S.DefMap (p ⁻¹' W) (a ∘ p) := by
  apply map_of_test
  apply iff_test (((hp.lift r).cat (second n r)).mem (Nat.add_pos_left hn _)
    (Nat.add_pos_left (Nat.add_pos_left (Nat.succ_pos _) _) _) hd)
  intro x
  constructor
  · rintro ⟨z,hz,he⟩
    have h := congrArg (fstCoord (κ+1+μ) r) he
    have hv := congrArg (Formula.last (κ+1+μ) r) he
    simp only [fstCoord_concat,Function.comp_apply] at h
    rw [last_concat,last_concat] at hv
    have he' := congrArg (unpack (κ+1) μ) h
    simp only [joint,unpack_cat,Prod.mk.eta] at he'
    subst z
    exact ⟨hz,hv.symm⟩
  · rintro ⟨hx,he⟩
    exact ⟨_,hx,congrArg (concatenate _) he.symm⟩

/-- Lemma 5.4 (lem:cap-atlas). Project away E in the ordered graph. -/
theorem location_terms : Tuple (joint ∘ location D) :=
  (first (κ+1) (μ+1)).cat
    (show Tuple (fun x ↦ (read D x).2.1) from fun i ↦ second (κ+1) (μ+1) (i.castAdd 1))

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-cells-domain). Joint definability
of an individual open energy interval over its base. -/
theorem region_def (h : Listed D W A) (i : Fin A.j) :
    D.C.S.DefSet (region D W A i) := by
  let T := location D ⁻¹' W
  have hr : 0 < ρ := Nat.add_pos_left (Nat.succ_pos _) _
  have hj := Nat.zero_lt_of_lt i.isLt
  have ha := RankAux.coord_def hr hj (array_over D hr h.2.2.2.1 (location_terms D)) i
  have hb := RankAux.coord_def hr hj (array_over D hr h.2.2.2.2.1 (location_terms D)) i
  have he : Term (fun x ↦ (read D x).2.2) := second (κ+1) (μ+1) ((0 : Fin 1).natAdd μ)
  have ht : Test D.C.S (fun x ↦ ∃ a b : ℝ,
      (x ∈ T ∧ a = A.α (location D x) i) ∧ (x ∈ T ∧ b = A.β (location D x) i) ∧
      a < (read D x).2.2 ∧ (read D x).2.2 < b) := by
    apply exists_real hr
    apply exists_real (Nat.succ_pos _)
    have hx := (first ρ 1).lift 1
    have hu := (second ρ 1 0).lift 1
    have hv := second (ρ+1) 1 0
    have hw := (he.lift 1).lift 1
    exact (scalar ha (Nat.succ_pos _) hr hx hu).conj
      ((scalar hb (Nat.succ_pos _) hr hx hv).conj
        ((hu.lt hw D.C.S).conj (hw.lt hv D.C.S)))
  exact iff_test ht fun x ↦
    ⟨fun ⟨_,_,⟨hx,ha⟩,⟨_,hb⟩,h⟩ ↦ ⟨hx,ha ▸ h.1,hb ▸ h.2⟩,
     fun h ↦ ⟨_,_,⟨h.1,rfl⟩,⟨h.1,rfl⟩,h.2⟩⟩

#print axioms array_over
#print axioms location_terms
#print axioms region_def

end DefinableGradient.Bands.Atlas
