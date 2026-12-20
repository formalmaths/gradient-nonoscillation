module

public import DefinableGradient.CapLabelInverse

/-! # Definability and exact inversion of the cap label -/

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

/-- Lemma 5.4 (lem:cap-atlas, it:cap-coordinate). On a single interval
the normalized joint label equation is equivalent to the implicit one. -/
theorem label_iff (a : F → Lists D) (w : F) (h : Listed D w.val (a w))
    (ht : readPair t ∈ D.parameters) (i : Fin (a w).j)
    (hv : EqOn v (span D (a w) i) (region D w.val (a w) i))
    (hz : (y, E) ∈ strip D w.val (a w) i t)
    (hp : 0 < width D (a w) i t y) (s : ℝ) :
    s = label D a u v (external (t, y, E)) ↔
      u (external (t, y, E)) = s * (width D (a w) i t y / (readPair t).2) := by
  have hr : external (t, y, E) ∈ active D a := mem_iUnion.mpr ⟨w,mem_iUnion.mpr
    ⟨i,(section_region D h i t (y, E)).mpr hz⟩⟩
  have hb := ht.2.1
  rw [label,ite_eq_left hr,(slice_location D t (y, E)).2,width_eq D h i hv hz]
  change s = (readPair t).2 * (width D (a w) i t y)⁻¹ * _ ↔ _
  field_simp
  constructor <;> intro he <;> linarith

/-- Lemma 5.4 (lem:cap-atlas). The label cylinder is definable for
each radius. -/
theorem cylinder_def {V : Set (Point μ)} (hd : D.C.S.DefSet V) (b : ℝ) :
    D.C.S.DefSet (Cap.pair '' (V ×ˢ Ioo 0 b)) := by
  apply iff_test (((first μ 1).mem (Nat.succ_pos _) (Nat.succ_pos _) hd).conj
    ((second μ 1 0).inSet D.C.S (convex_Ioo 0 b)))
  intro x
  constructor
  · exact fun hx ↦ ⟨readPair x,⟨hx.1,hx.2⟩,pair_read x⟩
  · rintro ⟨⟨y,s⟩,⟨hy,hs⟩,rfl⟩
    rw [Cap.pair,fstCoord_concat,last_concat]
    exact ⟨hy,hs⟩

/-- Lemma 5.4 (lem:cap-atlas, it:cap-smooth). The graph of F is the
part of the label equation lying inside this particular energy band. -/
theorem root_def {V : Set (Point μ)} {B : Set (Point μ × ℝ)} {b : ℝ}
    {e : Point μ × ℝ → ℝ} {S : Point ρ → ℝ} (hd : D.C.S.DefSet V)
    (hB : D.C.S.DefSet (Cap.pair '' B)) (hS : AtlasGraph D (singletonCoord ∘ (S ∘ input D)))
    (hs : ∀ z ∈ B, (readPair t, z) ∈ D.attained)
    (hm : ∀ z ∈ V ×ˢ Ioo 0 b, (z.1, e z) ∈ B)
    (he : ∀ z ∈ V ×ˢ Ioo 0 b, ∀ E, (z.1, E) ∈ B →
      (z.2 = S (external (t, z.1, E)) ↔ E = e z)) :
    Cap.DefGraph D.C.S (V ×ˢ Ioo 0 b) (singletonCoord ∘ e) := by
  have h := (Atlas.graph_iff D _).mp hS
  simp only [Function.comp_def,input_read] at h
  let n := μ + 1
  let x := fstCoord n 1
  let E := fun i ↦ Formula.last n 1 i 0
  let z := fun i ↦ ((readPair (x i)).1,E i)
  have hz : Tuple (fun i ↦ Cap.pair (z i)) := ((first μ 1).lift 1).cat (second n 1 0).single
  have ht : Tuple (fun _ : Point (n+1) ↦ t) := fun _ ↦ Formula.const _
  have hr : 0 < ρ := Nat.add_pos_left (Nat.succ_pos _) _
  apply EnergyBands.graph_iff.mpr
  apply scalar_of_test
  apply iff_test (((first n 1).mem (Nat.succ_pos _) (Nat.succ_pos _) (cylinder_def D hd b)).conj
    ((hz.mem (Nat.succ_pos _) (Nat.succ_pos _) hB).conj
      (scalar (f := S) h (Nat.succ_pos _) hr (ht.cat hz) ((second μ 1 0).lift 1))))
  intro i
  apply and_congr_right
  intro hi
  have hx : readPair (x i) ∈ V ×ˢ Ioo 0 b := by
    obtain ⟨p,hp,he⟩ := hi
    change Cap.pair p = x i at he
    rwa [← he,read_pair]
  have hb : Cap.pair (z i) ∈ Cap.pair '' B ↔ z i ∈ B := by
    constructor
    · rintro ⟨p,hp,he⟩
      have hh := congrArg readPair he
      rw [read_pair,read_pair] at hh
      exact hh ▸ hp
    · exact mem_image_of_mem _
  change (_ ∧ read D (external (t, z i)) ∈ D.attained ∧
    (readPair (x i)).2 = S (external (t, z i))) ↔ E i = e (readPair (x i))
  rw [hb,(slice_location D t (z i)).2]
  constructor
  · exact fun hh ↦ (he _ hx _ hh.1).mp hh.2.2
  · intro hh
    have hzi : z i ∈ B := by unfold z; rw [hh]; exact hm _ hx
    exact ⟨hzi,hs _ hzi,(he _ hx _ hzi).mpr hh⟩

#print axioms label_iff
#print axioms cylinder_def
#print axioms root_def

end DefinableGradient.Bands.Atlas
