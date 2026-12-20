module

public import DefinableGradient.ReturnExclusionRootInverse
public import DefinableGradient.ReturnExclusionFieldFamily
public import DefinableGradient.ExteriorVisitCost
public import DefinableGradient.Transfer
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), continuous visits to the anchored disk -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data)

open WidthVisits
variable (D : DiskVisits)

/-- Proposition 6.8 (prop:return). Every original base
test restricts to a test on the smooth width domain. -/
theorem base_trace {a : Point C.m → ℝ} {U : Set (Point C.m)}
    (ha : a ∈ C.accessed) (hU : U ∈ C.baseFamily) (ho : IsOpen U)
    (hc : ContDiffOn ℝ 3 a U) :
    let hm := (access C ha).1
    let hcol := (width_domain C ha hU ho hc).2.1
    ∀ V ∈ C.baseFamily, V ∩ U ∈ (width C ha hm hU ho hc hcol).family := by
  intro hm hcol V hV
  rw [family_eq C ha hm hU ho hc hcol]
  exact ⟨(base_family C hm).inter_mem hV hU,inter_subset_right⟩

#print axioms base_trace

/-- Proposition 6.8 (prop:return), after eq:return-slice. The actual
visit times and coordinates agree with the indicated composition
of inverse maps, using the factorization Λ = Φ ∘ θ. -/
theorem chart_visits :
    D.times = D.J ∩ D.x ⁻¹' (D.Φ '' (D.θ '' (D.W ×ˢ D.D))) ∧
    ∀ t ∈ D.times, (D.y t, D.z t) = D.invθ (D.invΦ (D.x t)) := by
  constructor
  · rw [D.domain,image_image,D.physical.image_eq]
    rfl
  · intro t ht
    have hp := (D.coordinates t ht).1
    have he := (disk_identities D t ht).1
    rw [← he,D.physical hp,Function.comp_apply,D.chart.2.2.2.2.1 (D.lift.2.1 hp),
      D.inverse.1 hp]

#print axioms chart_visits

/-- Proposition 6.8 (prop:return), the scalar u at a visit is the norm
of the normal profile used in Lemma 6.5. -/
theorem time_profile {t : ℝ} (ht : t ∈ D.𝓙) :
    ‖profile D.toWidth t‖ = (D.a (D.B t))⁻¹ * D.ρ t := by
  have hp := D.width.2.1 _ (D.tube.1 (D.coords t ht).1).1
  rw [profile,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,(D.radii.2.2 _ ht).2]

#print axioms time_profile

/-- Proposition 6.8 (prop:return). Apply Lemma 3.39
to c and the norm of the disk coordinate. The sign identity bounds
the profile. Each test is transferred on a late set of disk visits. -/
theorem continuous_visits (hk : D.K = 1) :
    ContinuousOn D.y D.times ∧ ContinuousOn (fun t ↦ ‖D.z t‖) D.times ∧
    D.Ldisk ⊆ D.𝓙 ∩ (fun t ↦ ‖profile D.toWidth t‖) ⁻¹' Icc 0 1 ∧
    ∀ V : Set (Point D.m), V ∩ D.U ∈ D.family →
      ∃ T ∈ D.𝓓, T ∩ D.Ldisk ⊆ D.y ⁻¹' V := by
  obtain ⟨_,hs,hc⟩ := disk_open D
  refine ⟨hc.fst.continuousOn,hc.snd.continuousOn.norm,?_,?_⟩
  · intro t ht
    rw [D.inDisk,D.closedDisk,hk] at ht
    obtain ⟨_,hb,hn,_⟩ := disk_identities D t ht.1
    have hp := (D.coordinates t ht.1).1
    have hpos := D.width.2.1 _ (D.tube.1 (D.coords t (hs ht.1)).1).1
    refine ⟨hs ht.1,norm_nonneg _,?_⟩
    change ‖profile D.toWidth t‖ ≤ 1
    rw [time_profile D (hs ht.1),inv_mul_le_iff₀ hpos,mul_one,(D.radii.2.2 _ (hs ht.1)).2,
      hn,hb]
    exact (closed_iff D.toAnchored hp.1 hp.2).mp ht.2
  · intro V hV
    obtain ⟨T,hT,_,_,htr⟩ := disk_inclusion D _ hV (1/2) (by constructor <;> norm_num)
    refine ⟨T,hT,?_⟩
    rw [D.inDisk]
    exact fun _ ht ↦ (htr ⟨ht.1,ht.2.1⟩).2.1.1

#print axioms continuous_visits

end DefinableGradient.Polar.Exclusion
