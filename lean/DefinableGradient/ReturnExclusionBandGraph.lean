module

public import DefinableGradient.ReturnExclusionBandMetric

/-! # Pull the global selector onto each energy band -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

variable (D : CapData)
local notation "κ" => D.C.k.val
local notation "μ" => (D.C.m + 1)
local notation "δ" => (κ + (μ + κ))
variable {f : AtlasInput D → AtlasTriple D} {ν : Point D.C.k × ℝ}
    {F : Point (D.C.m + 1) × ℝ → ℝ} {O : Set (Point (D.C.m + 1))}

variable {H : Set (Point (D.C.m + 1) × ℝ)}
open Levels.WorkOrder

/-- Proposition 6.8 (prop:return, eq:return-normalization).
Compose the selected triple with the fixed cap and energy coordinate.
All three coordinate blocks are definable on the band. -/
theorem band_parts (hν : ν ∈ D.parameters)
    (hf : AtlasGraph D (Levels.triple ∘ f)) (hd : D.C.S.DefSet (Cap.pair '' H))
    (hm : ∀ z ∈ H, (ν, z.1, F z) ∈ D.attained)
    (hF : Cap.DefGraph D.C.S H (singletonCoord ∘ F)) :
    let T := Cap.pair '' H
    let X := fun t : Point (μ + 1) ↦ f (ν, (readPair t).1, F (readPair t))
    D.C.S.DefMap T (fun t ↦ (X t).1) ∧ D.C.S.DefMap T (fun t ↦ (X t).2.1) ∧
      D.C.S.DefMap T (fun t ↦ (X t).2.2) := by
  intro T X
  have hx := base_projection (DiskWork.selected (Atlas.cap_level D hν)) hd
  let b := fun t : Point (μ + 1) ↦ (ν, (readPair t).1, F (readPair t))
  have hb : D.C.S.DefMap T (Atlas.input D ∘ b) := by
    apply binary_map (Nat.succ_pos _) (Nat.succ_pos _) one_pos hx (graph_iff.mp hF)
      (fun y s ↦ concatenate (Cap.pair ν) (concatenate y s))
    intro d x y h h'
    have hc : Tuple (fun _ : Point d ↦ Cap.pair ν) := fun _ ↦ Formula.const _
    exact hc.cat (h.cat h')
  have hmap : MapsTo (Atlas.input D ∘ b) T {t | Atlas.read D t ∈ D.attained} := by
    rintro _ ⟨z,hz,rfl⟩
    simpa only [mem_ofPred_eq,Function.comp_apply,Atlas.read_input,b,read_pair] using! hm z hz
  have hg : D.C.S.DefMap T (Levels.triple ∘ X) := by
    have h := RankAux.compose_def (Nat.add_pos_left (Nat.succ_pos _) _)
      hb ((Atlas.graph_iff D _).mp hf) hmap
    simpa only [Function.comp_def,Atlas.read_input] using h
  have hpart {q : ℕ} (π : AtlasTriple D → Point q) (hp : Tuple (π ∘ coordinates μ κ)) :
      D.C.S.DefMap T (π ∘ X) := by
    have hπ : D.C.S.DefMap (univ : Set (Point δ)) (π ∘ coordinates μ κ) := by
      apply map_of_test
      apply iff_test ((second δ q).eq (hp.lift q) D.C.S)
      exact fun _ ↦ ⟨fun h ↦ ⟨mem_univ _,h⟩,fun h ↦ h.2⟩
    have h := RankAux.compose_def (Nat.add_pos_left D.C.k.pos _) hg hπ (fun _ _ ↦ mem_univ _)
    simpa only [Function.comp_def,read_triple] using h
  exact ⟨hpart Prod.fst (first _ _),
    hpart (fun u ↦ u.2.1) (fun i ↦ second κ (μ + κ) (i.castAdd κ)),
    hpart (fun u ↦ u.2.2) (fun i ↦ second κ (μ + κ) (i.natAdd μ))⟩

/-- Proposition 6.8 (prop:return, eq:return-normalization).
The inverse of the positive metric and the scale act on the two
corresponding selected blocks. -/
theorem band_graphs (hν : ν ∈ D.parameters)
    (hf : AtlasGraph D (Levels.triple ∘ f)) (hd : D.C.S.DefSet (Cap.pair '' H))
    (hm : ∀ z ∈ H, (ν, z.1, F z) ∈ D.attained)
    (hF : Cap.DefGraph D.C.S H (singletonCoord ∘ F)) :
    let X := fun z ↦ f (ν, z.1, F z)
    Cap.DefGraph D.C.S H (fun z ↦ (X z).1) ∧ Cap.DefGraph D.C.S H (bandV D X) ∧
      Cap.DefGraph D.C.S H (bandP D X) := by
  intro X
  have hn : 0 < μ := Nat.succ_pos _
  have hp : 0 < μ + 1 := Nat.succ_pos _
  have hx := base_projection (DiskWork.selected (Atlas.cap_level D hν)) hd
  have hY : MapsTo (fstCoord μ 1) (Cap.pair '' H) D.C.polarDomain := by
    rintro _ ⟨z,hz,rfl⟩
    rw [Cap.pair,fstCoord_concat]
    exact (hm _ hz).2.1
  obtain ⟨hσ,hq,hA⟩ := band_parts D hν hf hd hm hF
  have hg : FrameCalc.MDef D.C.S D.C.polarDomain D.L.gbar := Comparison.metric_def D.C D.L
  have hi := hg.inv hn hn (fun x hy ↦
    ((Comparison.metric_bounds D.C D.L).1 x hy).2.det_pos.ne')
  have hG : FrameCalc.MDef D.C.S (Cap.pair '' H)
      (fun x ↦ (D.L.gbar (fstCoord μ 1 x))⁻¹) :=
    RankAux.compose_def hn hx hi hY
  have ha := RankAux.compose_def hn hx (Comparison.radius_data D.C D.L).2.2.1 hY
  exact ⟨graph_iff.mpr hσ,graph_iff.mpr (action_def hp hn hn hG hq),
    graph_iff.mpr (binary_map hp one_pos D.C.k.pos ha hA
      (fun r w ↦ r 0 • w) (fun hu hv i ↦ (hu 0).mul (hv i)))⟩

#print axioms band_parts
#print axioms band_graphs

end DefinableGradient.Polar.Exclusion
