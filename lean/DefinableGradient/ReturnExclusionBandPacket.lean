module

public import DefinableGradient.ReturnExclusionBandGraph

/-! # Regularity and bounds of the normalized band observations -/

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
variable {X : Point (D.C.m + 1) × ℝ → AtlasTriple D}
    {ν : Point D.C.k × ℝ} {F : Point (D.C.m + 1) × ℝ → ℝ} {O : Set (Point (D.C.m + 1))}

variable {H : Set (Point (D.C.m + 1) × ℝ)}
open Levels.WorkOrder

/-- Proposition 6.8 (prop:return, eq:return-normalization). The inverse
metric acts smoothly on the selected covector, and the scale acts
smoothly on the scaled transverse vector. -/
theorem band_smooth (hs : MapsTo Prod.fst H D.C.polarDomain)
    (hq : ContDiffOn ℝ 2 (fun z ↦ (X z).2.1) H)
    (hp : ContDiffOn ℝ 2 (fun z ↦ (X z).2.2) H) :
    ContDiffOn ℝ 2 (bandV D X) H ∧ ContDiffOn ℝ 2 (bandP D X) H := by
  have hi : ContDiffOn ℝ 2 (fun z ↦ (D.L.gbar z.1)⁻¹) H :=
    ((contDiffOn_infty.mp (inverse_matrix_smooth μ) 2).comp (Comparison.metric_smooth D.C D.L)
      (fun y hy ↦ ((Comparison.metric_bounds D.C D.L).1 y hy).2)).comp contDiffOn_fst hs
  have ha := (Comparison.radius_data D.C D.L).1.comp contDiffOn_fst hs
  exact ⟨(chartAction.contDiff.comp_contDiffOn hi).clm_apply hq,ha.smul hp⟩

/-- Proposition 6.8 (prop:return, eq:return-traces). Pack the actual
energy, direction and compactified derivative pair. -/
def bandPacket (F : Point μ × ℝ → ℝ) (X : Point μ × ℝ → AtlasTriple D) (z : Point μ × ℝ) :=
  concatenate (singletonCoord (F z)) (concatenate (X z).1
    (compactify (concatenate (bandV D X z) (bandP D X z))))

/-- Proposition 6.8 (prop:return, eq:return-traces). The physical
potential is bounded, the selected direction is a unit vector, and
compactification maps every derivative pair to the open unit ball. -/
theorem band_packet_bound (hm : ∀ z ∈ H, (ν, z.1, F z) ∈ D.attained)
    (hσ : MapsTo (fun z ↦ (X z).1) H (D.capAt ν)) :
    Bornology.IsBounded (bandPacket D F X '' H) := by
  obtain ⟨M,hM⟩ := (Comparison.potential D.C D.L).2.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (M^2 + (1^2 + 1^2)),?_⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨u,hu,hf⟩ := (hm z hz).2.2
  have hb : ‖F z‖ ≤ M := hM _ ⟨(z.1,u),hu.2.1,hf⟩
  have h : ‖(X z).1‖ = 1 := (hσ hz).1
  rw [Real.le_sqrt (norm_nonneg _) (by positivity),bandPacket,Fourth.norm_cat,Fourth.norm_cat,h]
  rw [show ‖singletonCoord (F z)‖ = ‖F z‖ from Barrier.scalarIsometry.norm_map _]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hb _)
    (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (compact_lt _).le _))

/-- Proposition 6.8 (prop:return, eq:return-traces). The chain rule
and definability of the component operations provide the hypotheses
of Lemma 5.3 on the whole open cylinder. -/
theorem band_packet (hm : ∀ z ∈ H, (ν, z.1, F z) ∈ D.attained)
    (hF : ContDiffOn ℝ 2 F H) (hFd : Cap.DefGraph D.C.S H (singletonCoord ∘ F))
    (hσ : ContDiffOn ℝ 2 (fun z ↦ (X z).1) H) (hσd : Cap.DefGraph D.C.S H (fun z ↦ (X z).1))
    (hσm : MapsTo (fun z ↦ (X z).1) H (D.capAt ν))
    (hV : ContDiffOn ℝ 2 (bandV D X) H) (hVd : Cap.DefGraph D.C.S H (bandV D X))
    (hP : ContDiffOn ℝ 2 (bandP D X) H) (hPd : Cap.DefGraph D.C.S H (bandP D X)) :
    ContDiffOn ℝ 1 (bandPacket D F X) H ∧ Bornology.IsBounded (bandPacket D F X '' H) ∧
    Cap.DefGraph D.C.S H (bandPacket D F X) := by
  refine ⟨?_,band_packet_bound D hm hσm,?_⟩
  · have hv := (unpack μ κ).symm.contDiff.comp_contDiffOn (hV.prodMk hP)
    have hc : ContDiff ℝ 2 (compactify : Point (μ + κ) → Point (μ + κ)) := by
      have hr : ContDiff ℝ 2 (fun x : Point (μ + κ) ↦ 1 + ‖x‖^2) :=
        contDiff_const.add (contDiff_id.norm_sq (𝕜 := ℝ))
      exact ((hr.sqrt (fun _ ↦ by positivity)).inv (fun _ ↦ by positivity)).smul contDiff_id
    have hh : ContDiff ℝ 2 singletonCoord := contDiff_euclidean.mpr fun _ ↦ contDiff_id
    exact ((unpack 1 δ).symm.contDiff.comp_contDiffOn ((hh.comp_contDiffOn hF).prodMk
      ((unpack κ (μ + κ)).symm.contDiff.comp_contDiffOn
        (hσ.prodMk (hc.comp_contDiffOn hv))))).of_le (by norm_num)
  · have hh : 0 < μ + 1 := Nat.succ_pos _
    have hn : 0 < μ + κ := Nat.add_pos_right _ D.C.k.pos
    have hv := binary_map hh (Nat.succ_pos _) D.C.k.pos (graph_iff.mp hVd)
      (graph_iff.mp hPd) concatenate (fun hu hw ↦ hu.cat hw)
    have hc := RankAux.compose_def hn hv (Lift.Sample.compact_def D.C.S hn)
      (fun _ _ ↦ mem_univ _)
    have hs := binary_map hh D.C.k.pos hn (graph_iff.mp hσd) hc
      concatenate (fun hu hw ↦ hu.cat hw)
    exact graph_iff.mpr (binary_map hh one_pos (Nat.add_pos_left D.C.k.pos _)
      (graph_iff.mp hFd) hs concatenate (fun hu hw ↦ hu.cat hw))

#print axioms band_smooth
#print axioms bandPacket
#print axioms band_packet_bound
#print axioms band_packet

end DefinableGradient.Polar.Exclusion
