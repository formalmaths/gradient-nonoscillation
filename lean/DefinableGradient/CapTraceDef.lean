module

public import DefinableGradient.CapTraceSmooth

/-! # Definability of the compactified data on the label cylinder -/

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
variable {s : ℝ} {V : Set (Point (D.C.m + 1))}
    {e : Point (D.C.m + 1) × ℝ → ℝ} {θ : Point (D.C.m + 1) × ℝ → Point D.C.k}

local notation "N₀" => (1 + δ)
variable {H : Set (Point (D.C.m + 1) × ℝ)}

/-- Lemma 5.4(vii) (lem:cap-atlas). Definability of all three selected
blocks along the band after substituting the increasing coordinate. -/
theorem parts_def (hν : ν ∈ D.parameters) (hd : D.C.S.DefSet (Cap.pair '' H))
    (hm : ∀ z ∈ H, (ν, z.1, e z) ∈ D.attained)
    (he : Cap.DefGraph D.C.S H (singletonCoord ∘ e)) :
    let T := Cap.pair '' H
    let f := fun x : Point (μ + 1) ↦ selector D (ν, (readPair x).1, e (readPair x))
    D.C.S.DefMap T (fun x ↦ (f x).1) ∧ D.C.S.DefMap T (fun x ↦ (f x).2.1) ∧
      D.C.S.DefMap T (fun x ↦ (f x).2.2) := by
  let C := DiskWork.selected (cap_level D hν)
  let b := fun x : Point (μ + 1) ↦ ((readPair x).1,e (readPair x))
  let n : ℕ+ := ⟨μ + 1,Nat.succ_pos _⟩
  have hE : D.C.S.DefScalar (Cap.pair '' H) (e ∘ readPair) := EnergyBands.graph_iff.mp he
  have hb := ChainRule.parameter_def C (p := n) (b := b) (base_projection C hd) hE
    (fun _ _ ↦ rfl)
  have hmap : MapsTo b (Cap.pair '' H) C.E := by
    rintro _ ⟨z,hz,rfl⟩
    dsimp only [b]
    rw [read_pair]
    exact (energy_iff D hν).mpr (hm z hz)
  dsimp only
  simp_rw [selector_eq D hν]
  exact ⟨ChainRule.selected_def C (p := n) C.definitions.1 hb hmap,
    ChainRule.selected_def C (p := n) C.definitions.2.1 hb hmap,
    ChainRule.selected_def C (p := n) C.definitions.2.2.1 hb hmap⟩

/-- Lemma 5.4(vii) (lem:cap-atlas, eq:cap-transform). The two
transformed derivative blocks before radial compactification. -/
theorem vector_def (hν : ν ∈ D.parameters) (hd : D.C.S.DefSet (Cap.pair '' H))
    (hm : ∀ z ∈ H, (ν, z.1, e z) ∈ D.attained)
    (he : Cap.DefGraph D.C.S H (singletonCoord ∘ e)) :
    D.C.S.DefMap (Cap.pair '' H) (vector D ν e ∘ readPair) := by
  have hn : 0 < μ := Nat.succ_pos _
  have hp : 0 < μ + 1 := Nat.succ_pos _
  have hx := base_projection (DiskWork.selected (cap_level D hν)) hd
  have hY : MapsTo (fstCoord μ 1) (Cap.pair '' H) D.C.polarDomain := by
    rintro _ ⟨z,hz,rfl⟩
    rw [Cap.pair,fstCoord_concat]
    exact (hm _ hz).2.1
  obtain ⟨_,hq,hA⟩ := parts_def D hν hd hm he
  have hg : FrameCalc.MDef D.C.S D.C.polarDomain D.L.gbar := Comparison.metric_def D.C D.L
  have hi := hg.inv hn hn (fun x hy ↦
    ((Comparison.metric_bounds D.C D.L).1 x hy).2.det_pos.ne')
  have hG : FrameCalc.MDef D.C.S (Cap.pair '' H)
      (fun x ↦ (D.L.gbar (fstCoord μ 1 x))⁻¹) :=
    RankAux.compose_def hn hx hi hY
  have ha := RankAux.compose_def hn hx (Comparison.radius_data D.C D.L).2.2.1 hY
  have hV := WorkOrder.action_def hp hn hn hG hq
  have hP := WorkOrder.binary_map hp one_pos D.C.k.pos ha hA
    (fun r w ↦ r 0 • w) (fun hu hv i ↦ (hu 0).mul (hv i))
  exact WorkOrder.binary_map hp hn D.C.k.pos hV hP concatenate (fun hu hv ↦ hu.cat hv)

/-- Lemma 5.4(vii) (lem:cap-atlas, eq:cap-extension-data).
Definability of the energy, angle, and compactified derivative packet. -/
theorem packet_def (hν : ν ∈ D.parameters) (hd : D.C.S.DefSet (Cap.pair '' H))
    (hm : ∀ z ∈ H, (ν, z.1, e z) ∈ D.attained)
    (he : Cap.DefGraph D.C.S H (singletonCoord ∘ e)) :
    Cap.DefGraph D.C.S H (packet D ν e) := by
  have hh : 0 < μ + 1 := Nat.succ_pos _
  have hn : 0 < μ + κ := Nat.add_pos_right _ D.C.k.pos
  have hc := RankAux.compose_def hn (vector_def D hν hd hm he)
    (Lift.Sample.compact_def D.C.S hn) (fun _ _ ↦ mem_univ _)
  have hs := WorkOrder.binary_map hh D.C.k.pos hn (parts_def D hν hd hm he).1 hc
    concatenate (fun hu hv ↦ hu.cat hv)
  exact EnergyBands.graph_iff.mpr (WorkOrder.binary_map hh one_pos
    (Nat.add_pos_left D.C.k.pos _) (EnergyBands.graph_iff.mp he) hs
    concatenate (fun hu hv ↦ hu.cat hv))

#print axioms parts_def
#print axioms vector_def
#print axioms packet_def

end DefinableGradient.Bands.Atlas
