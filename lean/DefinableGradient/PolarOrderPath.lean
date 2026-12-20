module

public import DefinableGradient.PolarOrderFamily

/-! # Profile trajectories and the derivative of excess energy -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.ExteriorOrder
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {O : Set (Point (C.m + 1))} {s t : ℝ}

/-- Theorem 4.8 (nri:polar), the profile domain over the small cylinder. -/
def domain := disk C ∩ (smallDomain C ×ˢ (univ : Set (Point C.k)))

/-- Theorem 4.8 (nri:polar). The compact profile space K. -/
def unitSet : Set (Point C.k) := {u | ‖u‖ = 1}

/-- Theorem 4.8 (nri:polar). The trajectory of Lemma 4.7 is
a profile trajectory on every eligible closed interval. -/
theorem trajectory (hO : O ∈ family C) (hi : Icc s t ⊆ times C O) :
    ProfileTrajectory (m := ⟨C.m + 1, Nat.succ_pos _⟩) (k := C.k)
      (domain C ∩ (smallDomain C ×ˢ unitSet C)) L.Y L.Z O s t
      (fun b ↦ (C.Q b,C.ω b)) := by
  obtain ⟨ho,_,hc⟩ := Comparison.path_smooth C
  refine ⟨?_,hc.mono (hi.trans inter_subset_left),fun _ hb ↦ ⟨(hi hb).2,mem_univ _⟩,?_⟩
  · intro b hb
    have hp := (Comparison.path_values C L (hi hb).1).1
    have hs := hO.2 (hi hb).2
    exact ⟨⟨hp.1,hs,mem_univ _⟩,hs,hp.2⟩
  intro b hb
  have hp := (hi (Ioo_subset_Icc_self hb)).1
  have he := (hc.contDiffAt (ho.mem_nhds hp)).differentiableAt one_ne_zero
  have hq : HasDerivAt C.Q (deriv C.Q b) b := he.fst.hasDerivAt
  have hω : HasDerivAt C.ω (deriv C.ω b) b := he.snd.hasDerivAt
  have h := hq.prodMk hω
  rw [Comparison.path_derivative C L hp] at h
  exact h

/-- Theorem 4.8 (nri:polar, eq:polar-derivative). The two chain rules
hold throughout the open time preimage, including interval endpoints. -/
theorem derivative (ho : IsOpen O) {φ : Point (C.m + 1) → ℝ} (hφ : ContDiffOn ℝ 1 φ O)
    (ht : t ∈ times C O) :
    HasDerivAt (fun b ↦ C.energy b - φ (C.Q b))
      (fderiv ℝ L.f (C.Q t,C.ω t) (deriv C.Q t,deriv C.ω t) -
        fderiv ℝ φ (C.Q t) (deriv C.Q t)) t := by
  obtain ⟨hp,_,hc⟩ := Comparison.path_smooth C
  have hd := (hc.contDiffAt (hp.mem_nhds ht.1)).differentiableAt one_ne_zero
  have hq : HasDerivAt C.Q (deriv C.Q t) t := hd.fst.hasDerivAt
  have hω : HasDerivAt C.ω (deriv C.ω t) t := hd.snd.hasDerivAt
  have hf := ((Comparison.potential C L).1.contDiffAt ((Comparison.disk_open C).2.mem_nhds
    (Comparison.path_values C L ht.1).1.1)).differentiableAt one_ne_zero
  have hg := (hφ.contDiffAt (ho.mem_nhds ht.2)).differentiableAt one_ne_zero
  have he : C.energy =ᶠ[𝓝 t] L.f ∘ (fun b ↦ (C.Q b,C.ω b)) :=
    (hp.eventually_mem ht.1).mono fun _ h ↦ (Comparison.path_values C L h).2
  exact ((hf.hasFDerivAt.comp_hasDerivAt t (hq.prodMk hω)).congr_of_eventuallyEq he).sub
    (hg.hasFDerivAt.comp_hasDerivAt t hq)

#print axioms domain
#print axioms unitSet
#print axioms trajectory
#print axioms derivative

end DefinableGradient.Polar.ExteriorOrder
