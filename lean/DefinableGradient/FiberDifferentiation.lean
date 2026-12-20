module

public import DefinableGradient.FiberComponents
public import DefinableGradient.FiberDomain
public import DefinableGradient.FiberExceptionLimit
public import DefinableGradient.UnaryMonotoneOriginal

/-! # Differentiation of a definable limit and the application over a point -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Unary
open OMinimal Minimum Formula

/-- Lemma 2.53 (nri:s2:diff). First select the open smooth cylindrical
domain. Control each vertical derivative by comparing s and 2s. Eliminate
the signed exceptional sets for the horizontal derivatives by the
coordinate-segment argument, then sum the finite coordinate bounds. -/
theorem differentiation_original : DifferentiationStatement := by
  intro S m k U ho hu D hDU hD f h hf hh T hT hlim
  have hbase : MapsTo (fstCoord m 1) D U := by
    intro z hz
    obtain ⟨x,hx,y,_,rfl⟩ := hDU hz
    simpa only [fstCoord_concat] using hx
  have hinterval (x) (hx : x ∈ U) : ∃ b > (0 : ℝ), ∀ s ∈ Ioo 0 b,
      concatenate x (singletonCoord s) ∈ D := by
    obtain ⟨_,b,hb,hs⟩ := vertical_interval hD x (hT x hx).2 (hlim x hx).1
    exact ⟨b,hb,fun s ht ↦ by
      have hr := hs ht
      rw [(hT x hx).2] at hr
      exact hr.2⟩
  obtain ⟨W,hWU,hWo,hw,O,hOD,hOo,hdO,hsmall,hhW,hfO,width,hdw,_,hwidth⟩ :=
    smooth_fiber_domain ho hu hD hf hh hinterval
  let Q := O ∩ (fstCoord m 1) ⁻¹' W
  have hQO : Q ⊆ O := inter_subset_left
  have hQW : MapsTo (fstCoord m 1) Q W := fun _ h ↦ h.2
  have hproj : Continuous (fstCoord m 1) := continuous_fst.comp (splitHomeo m).symm.continuous
  have hQo : IsOpen Q := hOo.inter (hWo.preimage hproj)
  have hQd : S.DefSet Q := (show Test S (fun z ↦ z ∈ O) from hdO).conj (by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rcases W.eq_empty_or_nonempty with rfl | hn
      · exact iff_test (Test.true_test S _).neg (fun _ ↦ by simp)
      · rw [hn.eq_univ]
        exact Test.true_test S _
    · exact (first m 1).mem (Nat.succ_pos _) hm hw)
  have hstrip (x) (hx : x ∈ W) (s) (hs : s ∈ Ioo 0 (width x)) :
      concatenate x (singletonCoord s) ∈ Q :=
    ⟨(hwidth x hx).2 s hs,by simpa only [mem_preimage,fstCoord_concat] using hx⟩
  let g := coordDiff f h
  let e := EuclideanSpace.basisFun (Fin m) ℝ
  let d (i : Fin k) (j : Fin m) (z : Point (m + 1)) :=
    fderiv ℝ (g i) z (concatenate (e j) (0 : Point 1))
  have H (i : Fin k) := coordinate_collar hbase hf hh (hQO.trans hOD) hQo hQd
    hQW hWo (hfO.mono hQO) hhW hstrip i
  have hz (i : Fin k) (x) (hx : x ∈ W) :
      Tendsto (fun s ↦ g i (concatenate x (singletonCoord s))) (𝓝[>] 0) (𝓝 0) := by
    apply difference_zero (hwidth x hx).1 _ (hlim x (hWU hx)).2
    intro s hs
    rw [(hT x (hWU hx)).2]
    exact ⟨hs.1,hOD (hQO (hstrip x hx s hs))⟩
  have hrad (i : Fin k) (x) (hx : x ∈ W) :
      Tendsto (fun s : ℝ ↦ s * |deriv (fun t ↦ f (concatenate x (singletonCoord t))) s i|)
        (𝓝[>] 0) (𝓝 0) := by
    let v := concatenate (0 : Point m) (singletonCoord 1)
    obtain ⟨_,_,hvert,hdf,he⟩ := H i
    have hl := radial_component (hwidth x hx).1 (hstrip x hx) (hdf v)
      (hvert x hx) (hz i x hx) (fun s hs ↦ (he x s (hstrip x hx s hs)).2.2.1)
    refine hl.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (hwidth x hx).1] with s hs using
      congrArg (fun y : ℝ ↦ s * |y|) (he x s (hstrip x hx s hs)).2.2.2
  obtain ⟨V,hVW,hVo,hVd,hcodim,hlimD⟩ := tangential_good_locus g d ho hWU hWo hw
    hsmall hdw (fun x hx ↦ (hwidth x hx).1) hstrip
    (fun i j ↦ (H i).2.2.2.1 (concatenate (e j) (0 : Point 1)))
    (fun i y hy ↦ ((H i).2.1.contDiffAt (hQo.mem_nhds hy)).differentiableAt one_ne_zero)
    (fun _ _ _ _ ↦ rfl) hz
  refine ⟨V,hVW.trans hWU,hVo,hVd,O,hOD,hOo,hdO,hcodim,hhW.mono hVW,hfO,?_⟩
  intro x hx
  have hxW := hVW hx
  refine ⟨width x,(hwidth x hxW).1,(hwidth x hxW).2,?_⟩
  apply finite_derivative_limit _ _ _ (fun i ↦ hrad i x hxW)
  intro j i
  refine (hlimD x hx i j).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (hwidth x hxW).1] with s hs
  obtain ⟨h₁,h₂⟩ := ((H i).2.2.2.2 x s (hstrip x hxW s hs)).2.1 (e j)
  exact h₁.trans h₂

/-- Lemma 2.54 (nri:s2:unary). Apply Lemma 2.53 to the
zero-dimensional base after taking the bounded monotone coordinate limits. -/
theorem unary_original : UnaryStatement :=
  unary_from_original_steps differentiation_original

#print axioms differentiation_original
#print axioms unary_original
end DefinableGradient.Unary
