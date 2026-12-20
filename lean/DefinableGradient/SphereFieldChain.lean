module

public import DefinableGradient.SphereFieldPath

/-! # The chart chain rule and the angular quotient rule -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Comparison
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {n : ℕ} {u : Point n → Point (C.m + 1)} {z : Point n → Point C.k}
  {p : Point (C.m + 1) × Point C.k}

open InnerProductSpace
variable {m k : ℕ}

variable {t : ℝ}

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-chain). Differentiate
the chart equation on the open visit set, then the identity
ρ² = ‖n‖² on the open positive times. -/
theorem chain (ht : t ∈ C.positiveTimes) :
    (deriv C.B t,deriv C.n t) = (L.b (C.Q t,C.ω t),L.v (C.Q t,C.ω t)) ∧
      deriv C.ρ t = ⟪C.ω t,deriv C.n t⟫ := by
  obtain ⟨ho,hc⟩ := Barrier.NoReturn.visits_data C.toNormal
  have hb := ((hc.fst.contDiffAt (ho.mem_nhds ht.1)).differentiableAt one_ne_zero).hasDerivAt
  have hn := ((hc.snd.contDiffAt (ho.mem_nhds ht.1)).differentiableAt one_ne_zero).hasDerivAt
  obtain ⟨hp,hr,_⟩ := path_smooth C
  have hr' := ((hr.contDiffAt (hp.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
  have hs : 0 < C.ρ t := ht.2
  constructor
  · have hΦ := (C.chart.1.contDiffAt
      (C.tube.2.1.mem_nhds (C.coords t ht.1).1)).differentiableAt one_ne_zero
    have h := hΦ.hasFDerivAt.comp_hasDerivAt t (hb.prodMk hn)
    have he : C.x =ᶠ[𝓝 t] C.Φ ∘ (fun r ↦ (C.B r,C.n r)) := by
      filter_upwards [hp.mem_nhds ht] with r hr
      exact (chart_path C hr).2.symm
    have hvel := (h.congr_of_eventuallyEq he).unique (C.flow.flow _ (C.time.domain C.visits.1 ht.1))
    have hp' := (path_values C L ht).1
    have hfield := L.velocity _ hp'
    dsimp only at hfield
    rw [L.radius _ hp'.1.1] at hfield
    change fderiv ℝ C.Φ (chartPoint C (C.Q t,C.ω t)) _ =
      C.X (C.Φ (chartPoint C (C.Q t,C.ω t))) at hfield
    rw [(chart_path C ht).1,(chart_path C ht).2] at hfield
    exact chart_inj C (C.coords _ ht.1).1 (hvel.trans hfield.symm)
  have he : (fun r ↦ C.ρ r * C.ρ r) =ᶠ[𝓝 t] fun r ↦ ‖C.n r‖ ^ 2 := by
    filter_upwards [ho.mem_nhds ht.1] with r h
    rw [(C.radii.2.2 r h).2,sq]
  have h := (hr'.mul hr').unique (hn.norm_sq.congr_of_eventuallyEq he)
  rw [(direction C ht).1,real_inner_smul_left]
  dsimp only at h
  field_simp
  linarith

/-- Lemma 4.7 (lem:sphere-field, it:sphere-path). The radial
derivative goes into Q'. The quotient rule for ρ⁻¹ n gives Z. -/
theorem path_derivative (ht : t ∈ C.positiveTimes) :
    (deriv C.Q t,deriv C.ω t) = (L.Y (C.Q t,C.ω t),L.Z (C.Q t,C.ω t)) := by
  obtain ⟨ho,hc⟩ := Barrier.NoReturn.visits_data C.toNormal
  have hb := ((hc.fst.contDiffAt (ho.mem_nhds ht.1)).differentiableAt one_ne_zero).hasDerivAt
  have hn := ((hc.snd.contDiffAt (ho.mem_nhds ht.1)).differentiableAt one_ne_zero).hasDerivAt
  obtain ⟨hp,hr,_⟩ := path_smooth C
  have hr' := ((hr.contDiffAt (hp.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
  have hs : 0 < C.ρ t := ht.2
  obtain ⟨hpair,hρ⟩ := chain C L ht
  obtain ⟨hb',hn'⟩ := Prod.mk.inj hpair
  obtain ⟨hY,hZ⟩ := L.polar _ (path_values C L ht).1
  apply Prod.ext
  · have hsingle : HasDerivAt (singletonCoord ∘ C.ρ) (singletonCoord (deriv C.ρ t)) t :=
      Barrier.scalarIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hr'
    have hq : HasDerivAt C.Q (concatenate (deriv C.B t) (singletonCoord (deriv C.ρ t))) t :=
      (unpack C.m 1).symm.hasFDerivAt.comp_hasDerivAt t (hb.prodMk hsingle)
    exact hq.deriv.trans (by rw [hρ,hn',hb']; exact hY.symm)
  · have he : C.ω =ᶠ[𝓝 t] C.ρ⁻¹ • C.n := by
      filter_upwards [hp.mem_nhds ht] with r h
      exact (direction C h).1
    have hd := (((hr'.inv hs.ne').smul hn).congr_of_eventuallyEq he).deriv
    have hq : C.Q t (Fin.last C.m) = C.ρ t := Fin.append_right _ _ (0 : Fin 1)
    rw [L.radius _ (path_values C L ht).1.1.1,hq,← hn'] at hZ
    change deriv C.ω t = L.Z (C.Q t,C.ω t)
    rw [hd,← inv_smul_smul₀ hs.ne' (L.Z _),hZ,project,smul_sub,← hρ,(direction C ht).1,
      smul_smul,smul_smul,Pi.inv_apply]
    rw [show -deriv C.ρ t / C.ρ t ^ 2 = -((C.ρ t)⁻¹ * (deriv C.ρ t * (C.ρ t)⁻¹)) by
      field_simp,neg_smul,sub_eq_add_neg,← mul_assoc]

#print axioms chain
#print axioms path_derivative

end DefinableGradient.Polar.Comparison
