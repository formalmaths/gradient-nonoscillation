module

public import DefinableGradient.ReturnDiskGridCut
public import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.Linarith

/-! # Lemma 6.5 (lem:return-work), the change of variables on one band -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.DiskWork
open Filter Topology MeasureTheory OMinimal Formula Minimum WithLp NormalChart

open Levels
local notation "T₀" => Ioo (0 : ℝ) 1

/-- Lemma 6.5 (lem:return-work), eq:return-h and eq:return-truncate.
One change of variables on the entire band, followed by the strict
sublevel cutoff for an arbitrary upper energy. -/
theorem band_integral {e v g h : ℝ → ℝ} (hc : ContDiffOn ℝ 2 e T₀)
    (hr : ∀ E, v E ∈ Icc 0 1) (hm : Monotone v) (hi : ∀ t ∈ T₀, v (e t) = t)
    (hg : IntegrableOn g T₀ volume)
    (ha : ∀ᵐ t ∂volume.restrict T₀, |deriv e t| * h (e t) = g t) :
    IntegrableOn h (e '' T₀) volume ∧
      ∀ E, (∫ x in e '' T₀, (Iio E).indicator h x) = ∫ t in (0 : ℝ)..v E, g t := by
  have hd (t) (ht : t ∈ T₀) : HasDerivWithinAt e (deriv e t) T₀ t :=
    ((hc.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt
      (by decide)).hasDerivAt.hasDerivWithinAt
  have hinj : InjOn e T₀ := fun t ht u hu htu ↦ (hi t ht).symm.trans
    ((congrArg v htu).trans (hi u hu))
  refine ⟨(integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hinj h).mpr
    (hg.congr_fun_ae (EventuallyEq.symm ha)),?_⟩
  intro E
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj,
    intervalIntegral.integral_of_le (hr E).1,integral_Ioc_eq_integral_Ioo,
    ← truncate hc.continuousOn hr hm hi E]
  have hs : MeasurableSet {t ∈ T₀ | e t < E} := by
    rw [truncate hc.continuousOn hr hm hi]
    exact measurableSet_Ioo
  rw [← inter_eq_self_of_subset_left (show {t ∈ T₀ | e t < E} ⊆ T₀ from
    fun _ ht ↦ ht.1),← Measure.restrict_restrict hs,← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [ha,ae_restrict_mem measurableSet_Ioo] with t ht ht'
  by_cases hlt : e t < E
  · rw [indicator_of_mem (show e t ∈ Iio E from hlt),
      indicator_of_mem (show t ∈ {t ∈ T₀ | e t < E} from ⟨ht',hlt⟩)]
    exact ht
  · rw [indicator_of_notMem (show e t ∉ Iio E from hlt),smul_zero,
      indicator_of_notMem (show t ∉ {t ∈ T₀ | e t < E} from fun h ↦ hlt h.2)]

#print axioms band_integral

/-- Lemma 6.5 (lem:return-work), the ordered energy ranges are
measurable and pairwise disjoint. Sum the single-band integrals.
The density vanishes off their union. -/
theorem stack_integral {r : ℕ} {e v g : Fin r → ℝ → ℝ} {h : ℝ → ℝ}
    (hc : ∀ i, ContDiffOn ℝ 2 (e i) T₀) (hr : ∀ i E, v i E ∈ Icc 0 1)
    (hm : ∀ i, Monotone (v i)) (hi : ∀ i, ∀ t ∈ T₀, v i (e i t) = t)
    (hg : ∀ i, IntegrableOn (g i) T₀ volume)
    (ha : ∀ i, ∀ᵐ t ∂volume.restrict T₀, |deriv (e i) t| * h (e i t) = g i t)
    (ho : ∀ i j, i < j → ∀ t ∈ T₀, ∀ u ∈ T₀, e i t < e j u)
    (hs : ∀ x, x ∉ ⋃ i, e i '' T₀ → h x = 0) :
    Integrable h ∧ ∀ E, (∫ x in Iio E, h x) = ∑ i, ∫ t in (0 : ℝ)..v i E, g i t := by
  let B := fun i ↦ e i '' T₀
  have hb i := band_integral (hc i) (hr i) (hm i) (hi i) (hg i) (ha i)
  have hint : Integrable h :=
    (integrableOn_finite_iUnion.mpr (fun i ↦ (hb i).1)).integrable_of_forall_notMem_eq_zero hs
  have hmeas (i) : MeasurableSet (B i) :=
    (isPreconnected_Ioo.image _ (hc i).continuousOn).measurableSet
  have hdis : Pairwise (fun i j ↦ Disjoint (B i) (B j)) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨t,ht,rfl⟩ ⟨u,hu,he⟩
    rcases hij.lt_or_gt with h|h
    · exact (ho i j h t ht u hu).ne he.symm
    · exact (ho j i h u hu t ht).ne he
  refine ⟨hint,fun E ↦ ?_⟩
  have hz (x) (hx : x ∉ ⋃ i, B i) : (Iio E).indicator h x = 0 :=
    by by_cases hx' : x ∈ Iio E
       · exact (indicator_of_mem hx' h).trans (hs x hx)
       · exact indicator_of_notMem hx' h
  rw [← integral_indicator measurableSet_Iio,← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    integral_iUnion_fintype hmeas hdis (fun _ ↦ (hint.indicator measurableSet_Iio).integrableOn)]
  exact Finset.sum_congr rfl fun i _ ↦ (hb i).2 E

#print axioms stack_integral

end DefinableGradient.Return.DiskWork

