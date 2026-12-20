module

public import DefinableGradient.AtlasFiber

/-! # The joint attained set for all cap parameters -/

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

/-- Lemma 5.4 (lem:cap-atlas). Joint variables ordered as (w,b,y,E). -/
def input (x : AtlasInput D) : Point ρ :=
  concatenate (Cap.pair x.1) (Cap.pair x.2)

/-- Lemma 5.4 (lem:cap-atlas). Recover the cap, base and energy. -/
def read (v : Point ρ) : AtlasInput D :=
  (readPair (fstCoord (κ+1) (μ+1) v),readPair (Formula.last (κ+1) (μ+1) v))

/-- Lemma 5.4 (lem:cap-atlas). Recover all four input blocks. -/
theorem read_input (x : AtlasInput D) : read D (input D x) = x := by
  simp only [read,input,fstCoord_concat,last_concat,read_pair]

/-- Lemma 5.4 (lem:cap-atlas). Reassemble all four input blocks. -/
theorem input_read (v : Point ρ) : input D (read D v) = v := by
  simp only [input,read,pair_read,split_coords]

/-- Lemma 5.4 (lem:cap-atlas). Unit centers and the strict radius interval. -/
theorem parameters_def : D.C.S.DefSet {u : Point (κ+1) | readPair u ∈ D.parameters} :=
  ((first κ 1).mem (Nat.succ_pos _) D.C.k.pos (unit_data D.C).2.2.1).conj
    ((second κ 1 0).inSet D.C.S (convex_Ioo 0 (1/4)))

/-- Lemma 5.4 (lem:cap-atlas, eq:cap-range). Project a direction at the
given energy satisfying the cap inequality, with the parameter variable. -/
theorem attained_def : D.C.S.DefSet {v | read D v ∈ D.attained} := by
  let w := fun v ↦ (read D v).1.1
  let b := fun v ↦ (read D v).1.2
  let y := fun v ↦ (read D v).2.1
  let t := fun v ↦ (read D v).2.2
  have hw : Tuple w := (first κ 1).lift (μ+1)
  have hb : Term b := (second κ 1 0).lift (μ+1)
  have hy : Tuple y := fun i ↦ second (κ+1) (μ+1) (i.castAdd 1)
  have ht : Term t := second (κ+1) (μ+1) ((0 : Fin 1).natAdd μ)
  have hn : 0 < ρ := Nat.add_pos_left (Nat.succ_pos _) _
  have h : Test D.C.S (fun v ↦ ∃ u : Point κ,
      ((y v,u) ∈ (ambient D).DK ∧ D.L.f (y v,u) = t v) ∧
        ‖u - w v‖^2 ≤ (b v)^2) := by
    apply exists_point hn D.C.k.pos
    exact (level_test (ambient D) (Nat.add_pos_left hn _)
      (hy.lift _) (second _ _) (ht.lift _)).conj
        (((second _ _).sub (hw.lift _)).sq.le (hb.lift _).sq D.C.S)
  apply iff_test (((first (κ+1) (μ+1)).mem hn (Nat.succ_pos _) (parameters_def D)).conj h)
  intro v
  constructor
  · rintro ⟨hv,u,⟨hu,he⟩,hd⟩
    have hp : 0 < b v := hv.2.1
    exact ⟨hv,hu.2.1,u,⟨⟨hu.2.2,(sq_le_sq₀ (norm_nonneg _) hp.le).mp hd⟩,
      hu.1,hu.2.2⟩,he⟩
  · rintro ⟨hv,hy,u,⟨⟨hs,hd⟩,hu⟩,he⟩
    exact ⟨hv,u,⟨⟨hu.1,hy,hs⟩,he⟩,(sq_le_sq₀ (norm_nonneg _) hv.2.1.le).mpr hd⟩

#print axioms input
#print axioms read
#print axioms read_input
#print axioms input_read
#print axioms parameters_def
#print axioms attained_def

end DefinableGradient.Bands.Atlas
