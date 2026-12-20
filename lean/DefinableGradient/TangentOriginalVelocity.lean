module

public import DefinableGradient.TangentOriginalMaps
public import DefinableGradient.TangentOriginalEnd

public import DefinableGradient.VariationEnd

/-! # Variation and convergence of the velocity in the moving case -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.Observations.Tangent
open Time Formula Minimum OMinimal

variable (C : Clock) {z : ℝ}
local notation "O" => oriented C.I z
local notation "x" => turn C.θ z
local notation "D" => chartD C.U (C.p z) (C.v z) (C.ε z)
local notation "w" => (fun r ↦ unitMap (z • C.X (x r)))

/-- Corollary 8.7 (nri:unit-tangent), eq:obs-unit. On a tail inside
the chart, trace positivity allows the normalized physical velocity to
be read from the definable chart field. -/
theorem velocity_chart (hc : ClocksStatement) (hz : z ∈ C.Z)
    (hd : ∀ r ∈ O, HasDerivAt x (z • C.X (x r)) r)
    {c : ℝ} (hc' : c ∈ O) (hmove : 0 ∉ deriv x '' (O ∩ Ioi c)) :
    let f := fun y ↦ unitMap (z • C.Y y)
    C.S.DefSet D ∧ C.S.DefMap D f ∧ ∃ d ∈ O ∩ Ioi c, x '' (O ∩ Ioi d) ⊆ D ∧
      ∀ r ∈ O ∩ Ioi d, f (x r) = w r ∧ w r = ‖deriv x r‖⁻¹ • deriv x r ∧ ‖w r‖ = 1 := by
  intro f
  obtain ⟨_,_,⟨hD,hY⟩,s,hs,hsub⟩ := hc C z hz
  obtain ⟨d,hd',hcd,hsd⟩ := later (open_end C hz) hc' hs
  refine ⟨hD,velocity_def hY z,d,⟨hd',hcd⟩,?_,?_⟩
  · rintro _ ⟨r,hr,rfl⟩
    exact hsub ⟨r,⟨hr.1,hsd.trans hr.2⟩,rfl⟩
  intro r hr
  have hu := C.turn_maps hz hr.1
  have hn : deriv x r ≠ 0 := fun he ↦ hmove ⟨r,⟨hr.1,hcd.trans hr.2⟩,he⟩
  have ht : 0 < (C.M (x r)).trace := (C.hM.2 _ hu).2.trace_pos
  rw [(hd r hr.1).deriv] at hn ⊢
  refine ⟨?_,unitMap_of_ne hn,norm_unitMap hn⟩
  unfold f
  rw [(C.fields.2.2 _ hu).2,smul_comm z,positive_normalization _ _ ht]

#print axioms velocity_chart

/-- Corollary 8.7 (nri:unit-tangent), it:velocity. Apply the bounded
observation clause of Corollary 8.5 on the chart. The reverse triangle
inequality transfers the unit norm to the limit. -/
theorem velocity (hc : ClocksStatement) (hz : z ∈ C.Z)
    (hd : ∀ r ∈ O, HasDerivAt x (z • C.X (x r)) r)
    {c : ℝ} (hc' : c ∈ O) (hmove : 0 ∉ deriv x '' (O ∩ Ioi c)) :
    ∃ a ∈ O ∩ Ioi c, ∃ e : Point C.n, ‖e‖ = 1 ∧
      (∀ r ∈ O ∩ Ioi a, deriv x r ≠ 0 ∧ w r = ‖deriv x r‖⁻¹ • deriv x r) ∧
      totalVariation (O ∩ Ioi a) w < ⊤ ∧ EndZero O (fun r ↦ ‖w r - e‖) := by
  let f := fun y ↦ unitMap (z • C.Y y)
  obtain ⟨hD,hf,d,hd',hsub,hunit⟩ := velocity_chart C hc hz hd hc' hmove
  have hs : D ⊆ C.U := by rintro _ ⟨y,hy,rfl⟩; exact hy.2
  have hi : O ∩ Ioi d ⊆ O ∩ x ⁻¹' D :=
    fun _ hr ↦ ⟨hr.1,hsub (mem_image_of_mem _ hr)⟩
  have hb : BddAbove ((fun r ↦ ‖f (x r)‖) '' (O ∩ Ioi d)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨r,hr,rfl⟩
    exact (congrArg norm (hunit r hr).1).trans_le (hunit r hr).2.2.le
  obtain ⟨a,ha,e,hvar,hlim⟩ := (variation_end hc C C.n D hs hD f hf).2 z hz d hd'.1 hi hb
  have hda : O ∩ Ioi a ⊆ O ∩ Ioi d := fun _ hr ↦ ⟨hr.1,lt_trans ha.2 hr.2⟩
  have heq : EqOn (f ∘ x) w (O ∩ Ioi a) := fun r hr ↦ (hunit r (hda hr)).1
  rw [variation_congr heq] at hvar
  have ho := open_end C hz
  have hre : EndZero O (fun r ↦ ‖w r - e‖) := by
    intro δ hδ
    obtain ⟨t,ht,hsmall⟩ := hlim δ hδ
    obtain ⟨b,hb,htb,hab⟩ := later ho ht ha.1
    refine ⟨b,hb,fun r hr ↦ ?_⟩
    change ‖w r - e‖ < δ
    rw [← heq (show r ∈ O ∩ Ioi a from ⟨hr.1,hab.trans hr.2⟩)]
    exact hsmall _ ⟨hr.1,htb.trans hr.2⟩
  have hca : c < a := lt_trans hd'.2 ha.2
  refine ⟨a,⟨ha.1,hca⟩,e,?_,fun r hr ↦ ⟨fun he ↦
    hmove ⟨r,⟨hr.1,hca.trans hr.2⟩,he⟩,(hunit _ (hda hr)).2.1⟩,hvar,hre⟩
  by_contra hne
  have hδ := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  obtain ⟨b,hb,hsmall⟩ := hre _ hδ
  obtain ⟨r,hr,hbr,hdr⟩ := later ho hb hd'.1
  have h := (abs_norm_sub_norm_le (w r) e).trans_lt (hsmall r ⟨hr,hbr⟩)
  rw [(hunit r ⟨hr,hdr⟩).2.2] at h
  exact (lt_irrefl _ h)

#print axioms velocity

end DefinableGradient.Observations.Tangent
