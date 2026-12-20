module

public import DefinableGradient.AngularWidth

/-! # Differentiating the limiting unit vector in the angular estimate -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Barrier
open OMinimal Formula Minimum Generic

/-- Lemma 2.56 (nri:s2:angular). Differentiate the actual
limiting map h of the selected unit vectors using Lemma 2.53. Choose a
continuous definable strip width into (0,R), and pass from the horizontal
Fréchet derivative to the ordinary derivative in the scalar parameter. -/
theorem angular_differentiation {S : OMinimal} {k : ℕ+} {U : Set (Point 1)}
    {Q : Set (Point 2)} {v : Point 2 → Point k} {h : Point 1 → Point k} {R : ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hdU : S.DefSet U) (hdQ : S.DefSet Q)
    (hQU : ∀ z ∈ Q, fstCoord 1 1 z ∈ U ∧ last 1 1 z 0 ∈ Ioo 0 R)
    (hv : S.DefMap Q v) (hh : S.DefMap U h)
    (hstrip : ∀ x ∈ U, ∃ b ∈ Ioo 0 R, ∀ r ∈ Ioo 0 b, concatenate x (singletonCoord r) ∈ Q)
    (hlim : ∀ x ∈ U, Tendsto (fun r ↦ v (concatenate x (singletonCoord r))) (𝓝[>] 0) (𝓝 (h x))) :
    ∃ V ⊆ U, IsOpen V ∧ S.DefSet V ∧ ∃ O ⊆ Q, IsOpen O ∧ S.DefSet O ∧
      dimension (U \ V) < 1 ∧ ContDiffOn ℝ 1 h V ∧ ContDiffOn ℝ 1 v O ∧
      ∃ width : Point 1 → ℝ, S.DefScalar V width ∧ ContinuousOn width V ∧
        ∀ x ∈ V, width x ∈ Ioo 0 R ∧ (∀ r ∈ Ioo 0 (width x), concatenate x (singletonCoord r) ∈ O) ∧
          Tendsto (fun r ↦ deriv
            (fun t ↦ v (concatenate (singletonCoord t) (singletonCoord r))) (x 0))
            (𝓝[>] 0) (𝓝 (deriv (fun t ↦ h (singletonCoord t)) (x 0))) := by
  let F (x : Point 1) := {r ∈ Ioi (0 : ℝ) | concatenate x (singletonCoord r) ∈ Q}
  have hQ : Q ⊆ image2 concatenate U (singletonCoord '' Ioi 0) := by
    intro z hz
    refine ⟨_,(hQU z hz).1,last 1 1 z,⟨last 1 1 z 0,(hQU z hz).2.1,?_⟩,
      split_coords (n := 1) (m := 1) z⟩
    ext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  have hF (x) (hx : x ∈ U) : (0 : ℝ) ∈ closure (F x) ∧
      Tendsto (fun r ↦ v (concatenate x (singletonCoord r))) (𝓝[F x] 0) (𝓝 (h x)) := by
    obtain ⟨b,hb,hs⟩ := hstrip x hx
    refine ⟨closure_mono (show Ioo 0 b ⊆ F x from fun r hr ↦ ⟨hr.1,hs r hr⟩) ?_,
      (hlim x hx).mono_left (nhdsWithin_mono 0 (fun _ hr ↦ hr.1))⟩
    rw [closure_Ioo hb.1.ne]
    exact left_mem_Icc.mpr hb.1.le
  obtain ⟨A,hAU,ha,hda,O,hOQ,hoO,hdO,he,hhA,hvO,hder⟩ :=
    Unary.differentiation_original S 1 k U hU hdU Q hQ hdQ v h hv hh F
      (fun _ _ ↦ ⟨fun _ hr ↦ hr.1,rfl⟩) hF
  obtain ⟨V,hV,width,hdw,hcw,hwidth⟩ := angular_width hR ha hda hdO (fun x hx ↦ by
    obtain ⟨b,hb,hbO,_⟩ := hder x hx
    exact ⟨b,hb,hbO⟩)
  have hA : Good S U A := ⟨hAU,ha,hda,Unary.dense_of_small_complement hU he⟩
  refine ⟨V,hV.sub.trans hAU,hV.op,hV.defSet,O,hOQ,hoO,hdO,by
    simpa only [Nat.cast_one] using (hA.trans hV).exceptional,hhA.mono hV.sub,hvO,
    width,hdw,hcw,?_⟩
  intro x hx
  obtain ⟨hw,hwo⟩ := hwidth x hx
  refine ⟨hw,hwo,?_⟩
  obtain ⟨_,_,_,hderiv⟩ := hder x (hV.sub hx)
  have hlin := (split_derivative_limit (Eventually.of_forall fun _ ↦ norm_nonneg _) (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_nonneg (show 0 < s from hs).le (norm_nonneg _)) hderiv).1
  have hL : Tendsto (fun r ↦ fderiv ℝ (fun y ↦ v (concatenate y (singletonCoord r))) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ h x)) := tendsto_iff_norm_sub_tendsto_zero.mpr hlin
  have hev : Continuous (fun L : Point 1 →L[ℝ] Point k ↦ L (singletonCoord 1)) :=
    continuous_id.clm_apply continuous_const
  have happ := (hev.tendsto (fderiv ℝ h x)).comp hL
  have hh' := (hhA.contDiffAt (ha.mem_nhds (hV.sub hx))).differentiableAt one_ne_zero
  rw [unary_base_deriv hh']
  refine happ.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hw.1] with r hr
  have hreg := (hvO.contDiffAt (hoO.mem_nhds (hwo r hr))).differentiableAt one_ne_zero
  exact (unary_base_deriv (hreg.comp x
    ((Unary.horizontal_smooth r).differentiable one_ne_zero x))).symm

#print axioms angular_differentiation
end DefinableGradient.Barrier
