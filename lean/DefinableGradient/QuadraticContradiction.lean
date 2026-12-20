module

public import DefinableGradient.QuadraticSelectionDomain

/-! # Contradiction on the open exceptional base -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Barrier
open OMinimal Formula Minimum

/-- Lemma 2.55 (nri:s2:quadratic). Differentiate the
two rescalings from the manuscript, first u/s and then g/s². On the last
remaining open base the chain rule gives 1≤0. The two exceptional
codimension estimates then force the original open bad base to be empty. -/
theorem contradiction {S : OMinimal} {m : ℕ} {k : ℕ+} {U W : Set (Point m)}
    {D : Set (Point (m + k.val))} {G : Point (m + k.val) → ℝ} {ε : Point m → ℝ}
    {F : Set (Point (m + 1))} {u : Point (m + 1) → Point k}
    (h : Data S m k U D G) (he : Positive S U ε) (hWU : W ⊆ U)
    (hW : IsOpen W) (hdW : S.DefSet W) (hdF : S.DefSet F)
    (hFW : ∀ z ∈ F, fstCoord m 1 z ∈ W ∧ 0 < last m 1 z 0) (hu : S.DefMap F u)
    (hmap : ∀ z ∈ F, concatenate (fstCoord m 1 z) (u z) ∈ D)
    (hbound : ∀ z ∈ F, baseNorm G (concatenate (fstCoord m 1 z) (u z)) = (last m 1 z 0) ^ 2 ∧
      ε (fstCoord m 1 z) * ‖vertGrad G (concatenate (fstCoord m 1 z) (u z))‖ ^ 2 ≤
        (last m 1 z 0) ^ 2)
    (hstrip : ∀ x ∈ W, ∃ b > (0 : ℝ), ∀ s ∈ Ioo 0 b, concatenate x (singletonCoord s) ∈ F)
    (hlim : ∀ x ∈ W, Tendsto (fun s : ℝ ↦ s⁻¹ * ‖u (concatenate x (singletonCoord s))‖)
      (𝓝[>] 0) (𝓝 0)) : W = ∅ := by
  obtain ⟨A,hAW,hA,hdA,O,hOF,hO,hdO,hsA,huO,hsmall⟩ :=
    first_selection hW hdW hdF hFW hu hstrip hlim
  let v (x : Point m) (s : ℝ) := u (concatenate x (singletonCoord s))
  let g (z : Point (m + 1)) := G (concatenate (fstCoord m 1 z) (u z))
  let C (x : Point m) := (Real.sqrt (ε x))⁻¹
  let T := O ∩ (fstCoord m 1) ⁻¹' A
  obtain ⟨hT,hdT,hTA,hg,hgO⟩ := selection_domain h hA hdA hOF hO hdO
    (fun z hz ↦ (hFW z hz).2) hu huO hmap
  have hstripT (x) (hx : x ∈ A) : ∃ b > (0 : ℝ), ∀ s ∈ Ioo 0 b,
      concatenate x (singletonCoord s) ∈ T := by
    obtain ⟨b,hb,hs,_⟩ := hsmall x hx
    exact ⟨b,hb,fun s ht ↦ ⟨hs s ht,by simpa only [mem_preimage,fstCoord_concat] using hx⟩⟩
  have hdata (x) (hx : x ∈ A) : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      DifferentiableAt ℝ (fun y ↦ v y s) x ∧ DifferentiableAt ℝ (v x) s ∧
      DifferentiableAt ℝ G (concatenate x (v x s)) ∧
      baseNorm G (concatenate x (v x s)) = s ^ 2 ∧
      ‖vertGrad G (concatenate x (v x s))‖ ≤ C x * s := by
    obtain ⟨b,hb,hs,_⟩ := hsmall x hx
    filter_upwards [Ioo_mem_nhdsGT hb] with s ht
    have hcat := hs s ht
    have hreg := (huO.contDiffAt (hO.mem_nhds hcat)).differentiableAt one_ne_zero
    have hGD : concatenate x (v x s) ∈ D := by
      simpa only [v,fstCoord_concat] using hmap _ (hOF hcat)
    have hval : baseNorm G (concatenate x (v x s)) = s ^ 2 ∧
        ε x * ‖vertGrad G (concatenate x (v x s))‖ ^ 2 ≤ s ^ 2 := by
      simp only [v]
      have hv := hbound _ (hOF hcat)
      simp only [fstCoord_concat,last_concat] at hv
      exact hv
    exact ⟨hreg.comp x ((Unary.horizontal_smooth s).differentiable one_ne_zero x),
      hreg.comp s ((Unary.vertical_smooth x).differentiable one_ne_zero s),
      (h.potential.1.contDiffAt (h.domain.1.mem_nhds hGD)).differentiableAt one_ne_zero,
      hval.1,norm_le_of_selector (he.2.2 x (hWU (hAW hx))) ht.1 (norm_nonneg _) hval.2⟩
  have hgzero (x) (hx : x ∈ A) : Tendsto
      (fun s : ℝ ↦ (s ^ 2)⁻¹ * |g (concatenate x (singletonCoord s))|) (𝓝[>] 0) (𝓝 0) := by
    have hxU := hWU (hAW hx)
    obtain ⟨_,_,_,hvert,_⟩ := hsmall x hx
    have hl := radial_quadratic_limit x (v x)
      (h.potential.1.continuousOn.continuousAt (h.domain.1.mem_nhds (h.section_mem x hxU)))
      (h.vanishes x hxU) (hlim x (hAW hx)) hvert
      ((hdata x hx).mono fun _ h ↦ ⟨h.2.1,h.2.2.1,h.2.2.2.2⟩)
    simpa only [g,v,fstCoord_concat] using hl
  obtain ⟨B,hBA,hBo,_,hsB,hgB⟩ :=
    second_selection hA hdA hT hdT hTA hg (hgO.mono inter_subset_left) hstripT hgzero
  have hBempty : B = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨_,_,_,_,hbase⟩ := hsmall x (hBA hx)
    apply base_chain_impossible x v
      ((hdata x (hBA hx)).mono fun _ h ↦ ⟨h.1,h.2.2⟩) hbase
    simpa only [g,v,fstCoord_concat] using hgB x hx
  have hAempty : A = ∅ := by
    have hsub := Unary.dense_of_small_complement hA hsB
    rwa [hBempty,closure_empty,subset_empty_iff] at hsub
  have hsub := Unary.dense_of_small_complement hW hsA
  rwa [hAempty,closure_empty,subset_empty_iff] at hsub

#print axioms contradiction
end DefinableGradient.Barrier
