module

public import DefinableGradient.ClockRegular
public import DefinableGradient.IncidenceOriginal

/-! # The interior side and translated metric -/

@[expose] public section
noncomputable section
namespace DefinableGradient

open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace Observations
open Blocks Annular

variable (C : Clock) {l η : ℝ}

/-- Corollary 8.5 (nri:variation).
Approach the interior time from side η. The oriented interval has
supremum ηl and the path tends to its value at l. -/
theorem at_interior (hl : l ∈ interior C.I) (hη : IsSign η) :
    let O := interior C.I ∩ (fun t ↦ η * t) ⁻¹' Iio (η * l)
    O.Nonempty ∧ IsOpen O ∧ Convex ℝ O ∧ oriented O η = approach C.I l η ∧
      IsLUB (oriented O η) (η * l) ∧
      EndLowerZero (oriented O η) (fun r ↦ ‖turn C.θ η r - C.θ l‖ ^ (1 : ℝ)) := by
  intro O
  have ho : IsOpen O := isOpen_interior.inter
    (isOpen_Iio.preimage (continuous_const.mul continuous_id))
  have hc : Convex ℝ O := C.hI.1.interior.inter
    ((convex_Iio _).linear_preimage (LinearMap.mul ℝ ℝ η))
  have hs : oriented O η = approach C.I l η := by
    rw [oriented, ho.interior_eq]
    ext r
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨show η * (η * t) ∈ interior C.I from (sign_twice hη t).symm ▸ ht.1, ht.2⟩
    · intro h
      exact ⟨η * r, ⟨h.1, show η * (η * r) < η * l from by rw [sign_twice hη]; exact h.2⟩,
        sign_twice hη r⟩
  obtain ⟨u, hu, _⟩ := approach_tail hl hη (V := univ) univ_mem
  have hn : (oriented O η).Nonempty := ⟨u, hs.symm ▸ hu⟩
  refine ⟨hn.of_image.mono interior_subset, ho, hc, hs, ?_⟩
  rw [hs]
  have htop (v : ℝ) (hv : v < η * l) : ∃ t ∈ approach C.I l η, v < t := by
    have h₀ : η * l ∈ orientedInterior C.I η := by
      change η * (η * l) ∈ interior C.I
      rwa [sign_twice hη]
    have hh := (orientedInterior_open C.I η).mem_nhds h₀
    obtain ⟨t, ⟨ht, hvt⟩, hlt⟩ : ((orientedInterior C.I η ∩ Ioi v) ∩ Iio (η*l)).Nonempty :=
      Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds
        (inter_mem hh (Ioi_mem_nhds hv))) self_mem_nhdsWithin)
    exact ⟨t, ⟨ht, hlt⟩, hvt⟩
  refine ⟨⟨fun _ h ↦ le_of_lt h.2, ?_⟩, ?_⟩
  · intro v hv
    by_contra! h
    obtain ⟨t, ht, htv⟩ := htop v h
    exact htv.not_ge (hv ht)
  · have hpath : ContinuousOn C.θ (interior C.I) :=
      Clock.path_continuous isOpen_interior (fun s hs t ht ↦
        C.hθ.2 s (interior_subset hs) t (interior_subset ht))
    have hlim := approach_limit (I := interior C.I)
      (show l ∈ interior (interior C.I) by rwa [interior_interior]) hη hpath
    have he : approach (interior C.I) l η = approach C.I l η := by
      simp only [approach, orientedInterior, interior_interior]
    rw [he] at hlim
    intro δ hδ a ha
    obtain ⟨s, hs, h⟩ := hlim δ hδ
    obtain ⟨t, ht, hm⟩ := htop (max a s) (max_lt ha.2 hs.2)
    refine ⟨t, ⟨ht, (max_lt_iff.mp hm).1⟩, ?_⟩
    simpa only [turn, Real.rpow_one] using h t ht (max_lt_iff.mp hm).2

/-- Corollary 8.5 (nri:variation, interior translated metric).
Translate the local Lipschitz neighborhood to a ball about zero.
The annular bound has exponent one on the original ball. -/
theorem at_metric (hl : l ∈ interior C.I) (hm : C.S.DefMatrix C.U C.M)
    (hlip : LocallyLipschitzOn C.U C.M) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L : ℝ, 0 < L ∧
    let B := Metric.ball (0 : Point C.n) δ
    let N := fun y ↦ C.M (C.θ l + y)
    MapsTo (fun y ↦ C.θ l + y) B C.U ∧ ContinuousOn N B ∧ C.S.DefMatrix B N ∧
      MetricValues B N ∧ AnnularBound (d := C.n) (U := B) (fun y ↦ N y.val) 0 L δ 1 := by
  obtain ⟨δ, hδ, hsub, L, hL, hc, hd, ha⟩ :=
    interior_metric C.hU.1 hm hlip (C.hθ.1 (interior_subset hl))
  have ht := OpenTime.translate_ball (C.θ l) (le_refl δ)
  refine ⟨δ, hδ, L, hL, fun _ h ↦ hsub (ht h), hc.comp
    (continuous_const.add continuous_id).continuousOn ht, ?_,
    fun _ h ↦ C.hM.2 _ (hsub (ht h)), ?_⟩
  · exact OpenTime.translate_def C.S (n := C.n) hd (C.S.defBall (n := C.n) 0 hδ) _ ht
  · intro x y hx hr hxy
    have h := ha ⟨C.θ l + x.val, ht x.property⟩ ⟨C.θ l + y.val, ht y.property⟩
    simp only [add_sub_cancel_left, add_sub_add_left_eq_sub] at h
    rw [sub_zero] at hx hr hxy ⊢
    exact h hx hr hxy

#print axioms at_interior
#print axioms at_metric

end Observations

end DefinableGradient
