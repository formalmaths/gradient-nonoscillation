module

public import DefinableGradient.ReturnMeasureArea
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith

/-! # Lemma 6.6 (nri:height), the one-dimensional area formula on measurable slices -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.Height
open Filter Topology MeasureTheory
open scoped ENNReal

variable {ρ τ l b : ℝ} {n : ℕ+} {f : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}

/-- Lemma 6.6 (nri:height), eq:height-radial. The domain in Lemma 6.3's
one-dimensional area bound may be a measurable subset of a C¹ domain.
Intersect each injective piece with this subset before counting the images. -/
theorem slice_area {g : ℝ → ℝ} {V T : Set ℝ}
    (hv : MeasurableSet V) (hg : ∀ x ∈ V, ContDiffAt ℝ 1 g x) (ht : MapsTo g V T)
    (hm : ∀ a ∈ T, {x ∈ V | g x = a ∧ deriv g x ≠ 0}.encard ≤ n.val) :
    ∫⁻ x in V, ENNReal.ofReal |deriv g x| ≤ n.val * volume T := by
  classical
  let U := {x | ContDiffAt ℝ 1 g x}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx ↦
    (show ContDiffAt ℝ 1 g x from hx).eventually (by simp)
  have hs : V ⊆ U := fun x hx ↦ hg x hx
  have hc : ContDiffOn ℝ 1 g U := fun x hx ↦ (show ContDiffAt ℝ 1 g x from hx).contDiffWithinAt
  obtain ⟨P,hP,hd,h⟩ := Central.area_pieces ho hc
  let A := fun i ↦ V ∩ P i
  let W := {x ∈ V | deriv g x ≠ 0}
  have he : ⋃ i, A i = W := by
    ext x
    simp only [A,← inter_iUnion,hP,W,mem_inter_iff,mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,hs h.1,h.2⟩⟩
  have ha (i) : A i ⊆ W := (subset_iUnion A i).trans he.subset
  have hA (i) : MeasurableSet (A i) := hv.inter (h i).1
  have hi (i) : InjOn g (A i) := (h i).2.mono inter_subset_right
  have hp : Pairwise fun i j ↦ Disjoint (A i) (A j) :=
    fun _ _ hne ↦ (hd hne).mono inter_subset_right inter_subset_right
  have hb (i) : MeasurableSet (g '' A i) :=
    (hA i).image_of_continuousOn_injOn
      (hc.continuousOn.mono (inter_subset_left.trans hs)) (hi i)
  have area (i) : ∫⁻ x in A i, ENNReal.ofReal |deriv g x| = volume (g '' A i) := by
    have hf (x) (hx : x ∈ A i) : HasDerivWithinAt g (deriv g x) (A i) x :=
      ((hg x hx.1).differentiableAt one_ne_zero).hasDerivAt.hasDerivWithinAt
    simpa only [mul_one,setLIntegral_const,one_mul] using
      (lintegral_image_eq_lintegral_abs_deriv_mul (hA i) hf (hi i) (fun _ ↦ 1)).symm
  let c := fun x ↦ ENNReal.ofReal |deriv g x|
  have hzero : V.indicator c = (⋃ i, A i).indicator c := by
    rw [he]
    funext x
    by_cases h : deriv g x = 0 <;> simp [indicator_apply,W,c,h]
  calc
    ∫⁻ x in V, c x = ∫⁻ x in ⋃ i, A i, c x := by
      rw [← lintegral_indicator hv,hzero,lintegral_indicator (MeasurableSet.iUnion hA)]
    _ = ∑' i, volume (g '' A i) := by
      rw [lintegral_iUnion hA hp]
      exact tsum_congr area
    _ ≤ _ := by
      apply Central.image_mass hp ha hb (ht.mono_left (fun _ hx ↦ hx.1))
      intro a ha'
      refine (Set.encard_mono ?_).trans (hm _ ha')
      exact fun x hx ↦ ⟨hx.1.1,hx.2,hx.1.2⟩

#print axioms slice_area

/-- Lemma 6.6 (nri:height), taking the absolute value of a nonvanishing
row preserves the magnitude of its derivative. -/
theorem abs_deriv {g : ℝ → ℝ} {v : ℝ} (hd : DifferentiableAt ℝ g v) (hn : g v ≠ 0) :
    |deriv (fun x ↦ |g x|) v| = |deriv g v| := by
  rcases hn.lt_or_gt with h | h
  · have he := (hasDerivAt_abs_neg h).comp v hd.hasDerivAt
    change |deriv ((|·|) ∘ g) v| = _
    rw [he.deriv,neg_one_mul,abs_neg]
  · have he := (hasDerivAt_abs_pos h).comp v hd.hasDerivAt
    change |deriv ((|·|) ∘ g) v| = _
    rw [he.deriv,one_mul]

#print axioms abs_deriv

/-- Lemma 6.6 (nri:height), eq:height-count and eq:height-radial.
Apply the one-dimensional formula to v ↦ |f(v,s)| at a fixed s. -/
theorem radial_slice (hb : 0 < b)
    (hc : ∀ z ∈ S, ContDiffAt ℝ 1 f z) (hs : MeasurableSet S)
    (hr : ∀ z ∈ S, |f z| ∈ Ioo b (2 * b)) {s : ℝ}
    (hm : ∀ a ∈ Ioo b (2 * b), {v : ℝ | (v,s) ∈ S ∧ |f (v,s)| = a ∧
      radial f v s ≠ 0}.encard ≤ n.val) :
    ∫⁻ v in {v : ℝ | (v,s) ∈ S}, ENNReal.ofReal |radial f v s| ≤
      n.val * ENNReal.ofReal b := by
  let V := {v : ℝ | (v,s) ∈ S}
  let g := fun v ↦ f (v,s)
  have hv : MeasurableSet V := hs.preimage (measurable_id.prodMk measurable_const)
  have hg (x) (hx : x ∈ V) : ContDiffAt ℝ 1 g x :=
    (hc _ hx).comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hn (x) (hx : x ∈ V) : g x ≠ 0 := abs_pos.mp (hb.trans (hr _ hx).1)
  have hd (x) (hx : x ∈ V) := abs_deriv ((hg x hx).differentiableAt one_ne_zero) (hn x hx)
  calc
    _ = ∫⁻ v in V, ENNReal.ofReal |deriv (fun x ↦ |g x|) v| :=
      setLIntegral_congr_fun hv (fun x hx ↦ congrArg ENNReal.ofReal (hd x hx).symm)
    _ ≤ n.val * volume (Ioo b (2 * b)) := by
      apply slice_area hv (fun x hx ↦ (hg x hx).abs (hn x hx)) (fun x hx ↦ hr _ hx)
      intro a ha
      apply le_trans _ (hm a ha)
      apply Set.encard_mono
      rintro x ⟨hx,he,hne⟩
      refine ⟨hx,he,?_⟩
      intro h
      apply hne
      exact abs_eq_zero.mp ((hd x hx).trans (abs_eq_zero.mpr h))
    _ = _ := by rw [Real.volume_Ioo,show 2 * b - b = b by ring]

#print axioms radial_slice

end DefinableGradient.Return.Height
