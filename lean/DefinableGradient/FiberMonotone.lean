module

public import DefinableGradient.ScalarMonotonicity
public import DefinableGradient.FiberTangential
import Mathlib.Topology.Order.Monotone

/-! # Applying unary monotonicity to the radial and tangential estimates -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Unary

/-- Lemma 2.53 (nri:s2:diff), nri:s2:opposite-signs. For a monotone
right germ, arbitrarily late values on both sides of the two thresholds
force the entire germ to lie between them. -/
theorem monotone_squeeze {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hm : MonotoneOn f (Ioo 0 a))
    (hlo : ∀ ε > 0, ∃ᶠ s in 𝓝[>] (0 : ℝ), -ε < f s)
    (hhi : ∀ ε > 0, ∃ᶠ s in 𝓝[>] (0 : ℝ), f s < ε) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨u,hu,hua⟩ := ((hhi ε hε).and_eventually (Ioo_mem_nhdsGT ha)).exists
  filter_upwards [Ioo_mem_nhdsGT hua.1] with t ht
  have hta : t ∈ Ioo 0 a := ⟨ht.1,ht.2.trans hua.2⟩
  obtain ⟨s,hs,hst⟩ := ((hlo ε hε).and_eventually (Ioo_mem_nhdsGT ht.1)).exists
  rw [Real.dist_eq,sub_zero,abs_lt]
  exact ⟨hs.trans_le (hm ⟨hst.1,hst.2.trans hta.2⟩ hta hst.2.le),
    (hm hta hua ht.2.le).trans_lt hu⟩

/-- Lemma 2.53 (nri:s2:diff), both uses of the monotonicity theorem after
the radial difference and opposite-sign estimates. -/
theorem definable_squeeze {S : OMinimal} {f : ℝ → ℝ}
    (hf : S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ f (x 0)))
    (hlo : ∀ ε > 0, ∃ᶠ s in 𝓝[>] (0 : ℝ), -ε < f s)
    (hhi : ∀ ε > 0, ∃ᶠ s in 𝓝[>] (0 : ℝ), f s < ε) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨a,ha,_,hm⟩ := ScalarCounts.right_monotonicity hf
  rcases hm with hm | hm | he
  · exact monotone_squeeze ha.1 hm.monotoneOn hlo hhi
  · have hn : MonotoneOn (fun t ↦ -f t) (Ioo 0 a) :=
      fun _ hx _ hy h ↦ neg_le_neg (hm.antitoneOn hx hy h)
    have hz := monotone_squeeze ha.1 hn
      (fun ε hε ↦ (hhi ε hε).mono fun _ h ↦ neg_lt_neg h)
      (fun ε hε ↦ (hlo ε hε).mono fun _ h ↦ by simpa using neg_lt_neg h)
    simpa using hz.neg
  · exact monotone_squeeze ha.1 (fun x hx y hy _ ↦ (he x hx y hy).le) hlo hhi

/-- Lemma 2.53 (nri:s2:diff), the radial limit at a fixed base and
coordinate, proved by the mean value inequality followed by monotonicity.
The definable germ F represents the scaled absolute vertical derivative. -/
theorem radial_limit {S : OMinimal} {f F : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hc : ContDiffOn ℝ 1 f (Ioo 0 b)) (hz : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hF : S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ F (x 0)))
    (he : ∀ᶠ s in 𝓝[>] (0 : ℝ), F s = s * |deriv f s|) :
    Tendsto (fun s : ℝ ↦ s * |deriv f s|) (𝓝[>] 0) (𝓝 0) := by
  apply (definable_squeeze hF ?_ ?_).congr' he
  · intro ε hε
    apply Eventually.frequently
    filter_upwards [he,self_mem_nhdsWithin] with s hs ht
    rw [hs]
    exact (neg_lt_zero.mpr hε).trans_le (mul_nonneg (show 0 ≤ s from le_of_lt ht) (abs_nonneg _))
  · intro ε hε
    refine ((scale_frequent hb hc hz hε).and_eventually (he.and self_mem_nhdsWithin)).mono ?_
    intro s hs
    rw [hs.2.1]
    simpa only [abs_mul,abs_of_pos (show 0 < s from hs.2.2)] using hs.1.2

#print axioms monotone_squeeze
#print axioms definable_squeeze
#print axioms radial_limit
end DefinableGradient.Unary
