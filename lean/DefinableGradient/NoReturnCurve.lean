module

public import DefinableGradient.NoReturnMotion
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Velocities along the visits to a normal chart -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Barrier.NoReturn
open NormalChart OMinimal Formula Minimum

variable (C : Normal)

/-- Lemma 2.59 (nri:s2:noreturn), openness of the visits and C¹ regularity
of both coordinates by the inverse chart. -/
theorem visits_data : IsOpen C.𝓙 ∧ ContDiffOn ℝ 1 (fun t ↦ (C.B t,C.n t)) C.𝓙 := by
  constructor
  · rw [C.visits.2]
    exact C.flow.path.continuousOn.isOpen_inter_preimage C.flow.interval.2.1 C.openV
  have hs := C.time.domain C.visits.1
  have hm : MapsTo C.x C.𝓙 C.V := fun _ ht ↦
    (show _ ∈ C.J ∩ C.x ⁻¹' C.V from C.visits.2 ▸ ht).2
  exact (C.chart.2.1.comp (C.flow.path.mono hs) hm).congr (fun t ht ↦ (C.coords t ht).2)

/-- Lemma 2.59 (nri:s2:noreturn), recovering the physical trajectory. -/
theorem chart_path {t} (ht : t ∈ C.𝓙) :
    chartMap C (concatenate (C.B t) (C.n t)) = C.x t := by
  rw [chartMap,Function.comp_apply,unpack_cat,(C.coords t ht).2]
  exact C.chart.2.2.2.2.2 (show t ∈ C.J ∩ C.x ⁻¹' C.V from C.visits.2 ▸ ht).2

/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:field), the coordinate velocities on the disk. -/
theorem velocity {t} (ht : t ∈ C.𝓙) (hz : concatenate (C.B t) (C.n t) ∈ disk C) :
    concatenate (deriv C.B t) (deriv C.n t) = field C (concatenate (C.B t) (C.n t)) := by
  obtain ⟨ho,hc⟩ := visits_data C
  have hb : DifferentiableAt ℝ C.B t :=
    (hc.fst.contDiffAt (ho.mem_nhds ht)).differentiableAt one_ne_zero
  have hn : DifferentiableAt ℝ C.n t :=
    (hc.snd.contDiffAt (ho.mem_nhds ht)).differentiableAt one_ne_zero
  have hpair := HasDerivAt.prodMk hb.hasDerivAt hn.hasDerivAt
  have hcat : HasDerivAt (fun u ↦ concatenate (C.B u) (C.n u))
      (concatenate (deriv C.B t) (deriv C.n t)) t :=
    (unpack C.m C.k.val).symm.hasFDerivAt.comp_hasDerivAt t hpair
  have hd := ((regular C).contDiffAt ((domain C).2.2.1.mem_nhds hz)).differentiableAt one_ne_zero
  have h := hd.hasFDerivAt.comp_hasDerivAt t hcat
  apply (field_iff C _ hz _).mp
  erw [der_action,chart_path C ht]
  refine (HasDerivAt.congr_of_eventuallyEq h ?_).unique
    (C.flow.flow t (C.time.domain C.visits.1 ht))
  filter_upwards [ho.mem_nhds ht] with u hu
  exact (chart_path C hu).symm

/-- Lemma 2.59 (nri:s2:noreturn, nri:s2:physical-motion), the barrier bounds up to and including
the endpoints of a nondegenerate compact interval. -/
theorem velocity_bounds {s t u : ℝ} (hst : s < t) (hu : u ∈ Icc s t) (hj : u ∈ C.𝓙)
    (hb : C.B u ∈ base C) (hy : ‖C.n u‖ ≤ radius C (C.B u)) :
    ‖derivWithin C.B (Icc s t) u‖ ≤ speed C (C.B u) ∧
    ‖derivWithin C.n (Icc s t) u + gradient (fun v ↦ potential C (concatenate (C.B u) v))
      (C.n u)‖ ≤ err C (C.B u) * ‖C.n u‖ := by
  obtain ⟨ho,hc⟩ := visits_data C
  have hb' : DifferentiableAt ℝ C.B u :=
    (hc.fst.contDiffAt (ho.mem_nhds hj)).differentiableAt one_ne_zero
  have hn' : DifferentiableAt ℝ C.n u :=
    (hc.snd.contDiffAt (ho.mem_nhds hj)).differentiableAt one_ne_zero
  have hq := uniqueDiffOn_Icc hst u hu
  rw [hb'.hasDerivAt.hasDerivWithinAt.derivWithin hq,hn'.hasDerivAt.hasDerivWithinAt.derivWithin hq]
  obtain ⟨h₁,he,h₂⟩ := physical_motion C hb hy
  have h := he.trans_le h₂
  have hv := velocity C hj (radius_ball C _ hb _ hy).1
  rw [← hv,fstCoord_concat] at h₁
  rw [← hv,last_concat] at h
  exact ⟨h₁,h⟩

#print axioms visits_data
#print axioms chart_path
#print axioms velocity
#print axioms velocity_bounds

end DefinableGradient.Barrier.NoReturn
