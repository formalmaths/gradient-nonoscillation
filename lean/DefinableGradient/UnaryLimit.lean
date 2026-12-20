module

public import DefinableGradient.Unary
public import DefinableGradient.UnarySmooth
public import DefinableGradient.UnaryScale
public import DefinableGradient.UnaryCoords

/-! # Unary derivative limits without the general differentiation theorem -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Unary

/-- Lemma 2.54 (nri:s2:unary), a common smooth interval and the small
derivative term, proved coordinatewise instead of invoking Lemma 2.53. -/
theorem smooth_and_small (S : OMinimal) {k : ℕ+} {a : ℝ}
    (ha : 0 < a) (u : ℝ → Point k)
    (hu : S.DefMap (singletonCoord '' Ioo 0 a) (fun z ↦ u (z 0)))
    {z : Point k} (hz : Tendsto u (𝓝[>] 0) (𝓝 z)) :
    ∃ b ∈ Ioo 0 a, ContDiffOn ℝ 1 u (Ioo 0 b) ∧
      Tendsto (fun s ↦ s * ‖deriv u s‖) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨f, hf, heq⟩ := extend_coords S u hu
  choose r hr hreg using fun i ↦ near_smooth S (f i) (hf i)
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i : Fin k, t ∈ Ioo 0 (r i) :=
    eventually_all.mpr fun i ↦ Ioo_mem_nhdsGT (hr i).1
  have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (min a 1) := Ioo_mem_nhdsGT (lt_min ha zero_lt_one)
  obtain ⟨b, hb, hbr⟩ := (hI.and hnear).exists
  have hba : b ∈ Ioo 0 a := ⟨hb.1, hb.2.trans_le (min_le_left _ _)⟩
  have he (i : Fin k) : EqOn (f i) (fun t ↦ u t i) (Ioo 0 b) :=
    fun t ht ↦ heq i t ⟨ht.1, ht.2.trans hb.2⟩
  have hcu : ContDiffOn ℝ 1 u (Ioo 0 b) := by
    apply contDiffOn_euclidean.mpr
    intro i
    exact ((hreg i).mono (Ioo_subset_Ioo le_rfl (hbr i).2.le)).congr (he i).symm
  refine ⟨b, hba, hcu, ?_⟩
  have hlim : Tendsto (fun s : ℝ ↦ s • deriv u s) (𝓝[>] 0) (𝓝 (0 : Point k)) := by
    apply tendsto_coords
    intro i
    have hfi : Tendsto (f i) (𝓝[>] 0) (𝓝 (z i)) := by
      refine (((PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i).tendsto z).comp hz).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hb.1] with x hx using (he i hx).symm
    refine (scale_limit S _ (hf i) (hr i).1 (hreg i) hfi).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hb.1] with s hs
    have hd := (hcu.differentiableOn one_ne_zero s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)
    change s * deriv (f i) s = s * deriv u s i
    rw [(he i).deriv isOpen_Ioo hs, deriv_coords u hd i]
  refine (tendsto_zero_iff_norm_tendsto_zero.mp hlim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < s from hs)]

/-- Lemma 2.54 (nri:s2:unary). Alternative proof with the same
unrestricted conclusion, independent of Lemma 2.53. -/
theorem unary_limit : UnaryStatement := by
  intro S k a ha u hb hu v hv
  obtain ⟨z, hz⟩ := bounded_limit S ha u hb hu
  obtain ⟨b, hba, hreg, hsmall⟩ := smooth_and_small S ha u hu hz
  exact ⟨b, hba, z, hreg, product_limit hv hba hreg hz hsmall⟩

#print axioms smooth_and_small
#print axioms unary_limit

end DefinableGradient.Unary
