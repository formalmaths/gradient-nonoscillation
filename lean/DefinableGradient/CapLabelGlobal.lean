module

public import DefinableGradient.CapLabelPositive

/-! # One definable normalized label on the joint attained set -/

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

open Levels.EnergyBands

variable {y : Point (D.C.m + 1)} {E : ℝ}

variable {u v : Point (D.C.k.val + 1 + (D.C.m + 1 + 1)) → ℝ}

variable (a : F → Lists D) [Finite F] (ha : ∀ w, Listed D w.val (a w))
    (hu : ∀ w i, EqOn u (increment D (a w) i) (region D w.val (a w) i))
    (hv : ∀ w i, EqOn v (span D (a w) i) (region D w.val (a w) i))

/-- Lemma 5.4 (lem:cap-atlas, after eq:cap-unit). S is zero
elsewhere and b v⁻¹ u on the union of open intervals. -/
def label (u v : Point ρ → ℝ) (x : Point ρ) : ℝ := by
  classical
  exact if x ∈ active D a then (read D x).1.2 * (v x)⁻¹ * u x else 0

include ha hu hv

/-- Lemma 5.4 (lem:cap-atlas, it:cap-coordinate). The normalized
label takes values in [0,1/4) everywhere, also at isolated energies. -/
theorem label_range : MapsTo (label D a u v ∘ input D) D.attained (Ico 0 (1/4)) := by
  intro z _
  let x := input D z
  change label D a u v x ∈ _
  unfold label
  split
  · rename_i hx
    obtain ⟨hz,hp,hl⟩ := active_bounds D a ha hu hv hx
    have hb := hz.1.2
    have hv' := hp.trans hl
    refine ⟨(mul_pos (mul_pos hb.1 (inv_pos.mpr hv')) hp).le,?_⟩
    rw [mul_assoc,← div_eq_inv_mul]
    exact (mul_lt_of_lt_one_right hb.1 ((div_lt_one hv').mpr hl)).trans hb.2
  · exact ⟨le_rfl,by norm_num⟩

/-- Lemma 5.4 (lem:cap-atlas). Test the normalized label by clearing
the positive denominator, using the zero graph off the active union. -/
theorem label_def (hdu : D.C.S.DefScalar (active D a) u)
    (hdv : D.C.S.DefScalar (active D a) v) :
    AtlasGraph D (singletonCoord ∘ (label D a u v ∘ input D)) := by
  let R := active D a
  let X := fstCoord ρ 1
  let s := fun z ↦ Formula.last ρ 1 z 0
  have hr : 0 < ρ := Nat.add_pos_left (Nat.succ_pos _) _
  have hb : Term (fun x ↦ (read D x).1.2) := (second κ 1 0).lift (μ+1)
  have h : Test D.C.S (fun z ↦ ∃ p q : ℝ, (X z ∈ R ∧ p = u (X z)) ∧
      (X z ∈ R ∧ q = v (X z)) ∧ s z * q = (read D (X z)).1.2 * p) := by
    apply exists_real (Nat.succ_pos _)
    apply exists_real (Nat.succ_pos _)
    have hx := ((first ρ 1).lift 1).lift 1
    have hp := (second (ρ+1) 1 0).lift 1
    have hq := second (ρ+1+1) 1 0
    have hs := ((second ρ 1 0).lift 1).lift 1
    exact (scalar hdu (Nat.succ_pos _) hr hx hp).conj
      ((scalar hdv (Nat.succ_pos _) hr hx hq).conj
        ((hs.mul hq).eq ((((hb.lift 1).lift 1).lift 1).mul hp) D.C.S))
  apply (Atlas.graph_iff D _).mpr
  simp only [Function.comp_def,input_read]
  apply scalar_of_test (f := label D a u v)
  have hx {Z : Set (Point ρ)} (hd : D.C.S.DefSet Z) := (first ρ 1).mem (Nat.succ_pos _) hr hd
  apply iff_test ((hx (attained_def D)).conj
    (h.disj ((hx (active_def D a ha)).neg.conj ((second ρ 1 0).eq (Formula.const 0) D.C.S))))
  intro z
  apply and_congr_right
  intro _
  change (_ ∨ (X z ∉ R ∧ s z = 0)) ↔ s z = label D a u v (X z)
  by_cases hh : X z ∈ active D a
  · have hp := (active_bounds D a ha hu hv hh).2
    have hn := (hp.1.trans hp.2).ne'
    rw [label,ite_eq_left hh]
    constructor
    · rintro (⟨_,_,⟨_,rfl⟩,⟨_,rfl⟩,he⟩|h')
      · apply (mul_right_cancel₀ hn)
        rw [he]
        field_simp
      · exact (h'.1 hh).elim
    · intro he
      refine Or.inl ⟨_,_,⟨hh,rfl⟩,⟨hh,rfl⟩,?_⟩
      rw [he]
      field_simp
  · rw [label,ite_eq_right hh]
    exact ⟨fun h' ↦ h'.elim (fun ⟨_,_,h,_⟩ ↦ (hh h.1).elim) And.right,
      fun he ↦ Or.inr ⟨hh,he⟩⟩

#print axioms label
#print axioms label_range
#print axioms label_def

end DefinableGradient.Bands.Atlas
