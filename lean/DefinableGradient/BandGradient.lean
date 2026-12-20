module

public import DefinableGradient.Bands
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Recovery of labels and the endpoint gradient

Parts (i) and (iii) of Lemma 5.6. The derivative limits are taken at a fixed base.
-/

@[expose] public section
noncomputable section
open Set Matrix Filter Topology
open scoped RealInnerProductSpace
namespace DefinableGradient.Bands
open NormalChart

/-- Lemma 5.6(i) (it:cap-label-limit). Compare the labels with a fixed
interior position at either endpoint, as in eq:cap-distance. -/
theorem recover_label (B : Band) {y} (hy : y ∈ B.O)
    {r : ℝ} (hr : r ∈ ({0, B.radius} : Set ℝ)) :
    ∀ u : ℕ → Point (B.C.m + 1) × ℝ, (∀ i, u i ∈ B.O ×ˢ Ioo 0 B.radius) →
      Tendsto (fun i ↦ (u i).1) atTop (𝓝 y) → Tendsto (B.F ∘ u) atTop (𝓝 (B.E r y)) →
      Tendsto (fun i ↦ (u i).2) atTop (𝓝 r) := by
  intro u hu hy' hF
  have ht (t : ℝ) (ht : t ∈ Ioo 0 B.radius) :
      Tendsto (fun i ↦ B.F ((u i).1, t)) atTop (𝓝 (B.F (y, t))) := by
    have h := B.regular.1.continuousOn (y, t) ⟨hy, ht⟩
    exact h.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hy'.prodMk_nhds tendsto_const_nhds, Eventually.of_forall fun i ↦ ⟨(hu i).1, ht⟩⟩)
  have hbound (t : ℝ) (ht : t ∈ Ioo 0 B.radius) :
      B.F (y, t) ∈ Ioo (B.E 0 y) (B.E B.radius y) := (B.labels y hy).2.2.1.1 ht
  have hmono (i : ℕ) := (B.labels _ (hu i).1).2.1.monotoneOn
  rw [tendsto_order]
  rcases hr with h | h
  · have hr : r = 0 := h
    subst r
    refine ⟨fun a ha ↦ Eventually.of_forall (fun i ↦ ha.trans (hu i).2.1), ?_⟩
    intro b hb
    obtain ⟨t, ht₁, ht₂⟩ := exists_between (lt_min hb B.size.1)
    have hi : t ∈ Ioo 0 B.radius := ⟨ht₁, (lt_min_iff.mp ht₂).2⟩
    filter_upwards [hF.eventually_lt (ht t hi) (hbound _ hi).1] with i he
    have hlt : (u i).2 < t := lt_of_not_ge fun hge ↦
      he.not_ge (hmono i hi (hu i).2 hge)
    exact hlt.trans (lt_min_iff.mp ht₂).1
  · have hr : r = B.radius := h
    subst r
    refine ⟨?_, fun a ha ↦ Eventually.of_forall (fun i ↦ (hu i).2.2.trans ha)⟩
    intro b hb
    obtain ⟨t, ht₁, ht₂⟩ := exists_between (max_lt hb B.size.1)
    have hi : t ∈ Ioo 0 B.radius := ⟨(max_lt_iff.mp ht₁).2, ht₂⟩
    filter_upwards [(ht t hi).eventually_lt hF (hbound _ hi).2] with i he
    have hlt : t < (u i).2 := lt_of_not_ge fun hge ↦
      he.not_ge (hmono i (hu i).2 hi hge)
    exact (max_lt_iff.mp ht₁).1.trans hlt

/-- Lemma 5.6(iii) (eq:cap-endpoint). Pair the transposed derivative
against any fixed base vector. -/
theorem transpose_pairing {m k : ℕ} (σ : Point m → Point k) (y w : Point m) (p : Point k) :
    ⟪w, toEuclideanLin (jacobian σ y).transpose p⟫ = ⟪fderiv ℝ σ y w, p⟫ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, jacobian,
    LinearEquiv.apply_symm_apply, LinearMap.adjoint_inner_right]
  rfl

/-- Lemma 5.6(iii) (eq:cap-endpoint). At a fixed base point restrict both
joint limits to the label direction and pass to the limit in the base gradient. -/
theorem band_gradient (B : Band) {y} (hy : y ∈ B.O)
    {r : ℝ} (hr : r ∈ ({0, B.radius} : Set ℝ))
    (hv : Tendsto B.V (𝓝[B.O ×ˢ Ioo 0 B.radius] (y, r)) (𝓝 (B.vEnd r y)))
    (hp : Tendsto B.P (𝓝[B.O ×ˢ Ioo 0 B.radius] (y, r)) (𝓝 (B.pEnd r y))) :
    gradient (B.E r) y = toEuclideanLin (B.L.gbar y) (B.vEnd r y) +
      toEuclideanLin (jacobian (B.σEnd r) y).transpose (B.pEnd r y) := by
  let L := 𝓝[Ioo 0 B.radius] r
  have hL : NeBot L := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ioo B.size.1.ne]
    rcases hr with h | h
    · rw [show r = 0 from h]
      exact left_mem_Icc.mpr B.size.1.le
    · rw [show r = B.radius from h]
      exact right_mem_Icc.mpr B.size.1.le
  have hpair : Tendsto (fun s ↦ (y, s)) L (𝓝[B.O ×ˢ Ioo 0 B.radius] (y, r)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ⟨hy, hs⟩
  have hd := (B.limits y hy r hr).2
  have hg : Tendsto (fun s ↦ gradient (fun z ↦ B.F (z, s)) y) L (𝓝 (gradient (B.E r) y)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun _ ↦ le_add_of_nonneg_right (norm_nonneg _)) hd)
  have hσ : Tendsto (fun s ↦ fderiv ℝ (fun z ↦ B.σ (z, s)) y) L
      (𝓝 (fderiv ℝ (B.σEnd r) y)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun _ ↦ le_add_of_nonneg_left (norm_nonneg _)) hd)
  have hV := (toEuclideanLin (B.L.gbar y)).continuous_of_finiteDimensional.continuousAt.tendsto.comp
    (hv.comp hpair)
  apply ext_inner_left ℝ
  intro w
  rw [inner_add_right, transpose_pairing]
  have hc : Continuous (fun T : Point (B.C.m + 1) →L[ℝ] Point B.C.k ↦ T w) := by fun_prop
  have hw := hc.continuousAt.tendsto.comp hσ
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds.inner hg)
    ((tendsto_const_nhds.inner hV).add (hw.inner (hp.comp hpair))) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [(B.derivatives y hy s hs).1, inner_add_right, transpose_pairing]
  rfl

#print axioms recover_label
#print axioms transpose_pairing
#print axioms band_gradient

end DefinableGradient.Bands
