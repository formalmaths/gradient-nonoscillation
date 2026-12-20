module

public import DefinableGradient.CapEndCells
public import DefinableGradient.CapEndDerivative
public import DefinableGradient.CapEndTolerance

/-! # Joint convergence at a label endpoint -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Cap
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Endpoint

/-- Lemma 5.3 (lem:cap-extension, eq:cap-extension). Obtain the pointwise
limits by reflection, choose the tolerance using the joint oscillation,
and make the three base maps regular simultaneously with 2.53.
The triangle inequality in eq:cap-vanishing forces zero oscillation. -/
theorem cap_extension_original : CapExtensionStatement := by
  intro S j l O ho hd b hb w hw D G _ hbd hg
  obtain ⟨A,ha,hA,hlim⟩ := endpoint_map hd hb hw hbd hg
  let Δ := oscillation O b w G A
  have hΔ : S.DefScalar O Δ := oscillation_def hd hb hw hbd hg ha
  obtain ⟨τ,ht,hpos,hτ⟩ := tolerance hb hd hg ha hΔ hlim
  obtain ⟨X,hx,hc⟩ := open_cells ho hd l.pos ha
  obtain ⟨Y,hy,hdc⟩ := continuous_cells ho hd hΔ
  obtain ⟨Z,hz,htc⟩ := continuous_cells ho hd ht
  obtain ⟨V,hv,hb'⟩ := base_derivative ho hd hb hw hg ha hA
  let W := X ∩ Y ∩ Z ∩ V
  have hW : Generic.Good S O W := ((hx.inter hy).inter hz).inter hv
  refine ⟨W,hW.sub,hW.op,hW.defSet,A,S.defMap_subset j.pos l.pos ha hW.defSet hW.sub,
    hc.mono (fun _ hu ↦ hu.1.1.1),hW.exceptional,fun y h ↦ ⟨?_,hb' _ h.2⟩⟩
  have hyO := hW.sub h
  have := (approaches hb hw hyO).2
  have he : Δ y = 0 := cap_vanishing
    (hc.continuousOn.continuousAt (hx.op.mem_nhds h.1.1.1))
    (hdc.continuousAt (hy.op.mem_nhds h.1.1.2))
    (htc.continuousAt (hz.op.mem_nhds h.1.2)) (hpos y hyO).1
    (oscillation_nonneg hb hw hbd hyO) rfl hτ
  apply tendsto_order.2
  refine ⟨fun r hr ↦ Eventually.of_forall fun z ↦ hr.trans_le (norm_nonneg _),?_⟩
  exact (limsup_le_iff (isCoboundedUnder_le_of_le _ (fun _ ↦ norm_nonneg _))
    (error_bounded hbd (A y))).mp he.le

#print axioms cap_extension_original

end DefinableGradient.Cap
