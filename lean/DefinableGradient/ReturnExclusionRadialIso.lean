module

public import DefinableGradient.ReturnExclusionRadialPoints

/-! # Isolated values on a real fiber -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Levels Cover

/-- Proposition 6.8 (prop:return, eq:return-isolated). A point of G
cut out as a singleton by an open interval centered at the point. -/
def iso (G : Set ℝ) : Set ℝ :=
  {v ∈ G | ∃ r : ℝ, 0 < r ∧ G ∩ Ioo (v-r) (v+r) = {v}}

/-- Proposition 6.8 (prop:return, eq:return-isolated). The centered
interval formulation is equivalent to local uniqueness. -/
theorem mem_iso {G : Set ℝ} {v : ℝ} :
    v ∈ iso G ↔ v ∈ G ∧ ∀ᶠ u in 𝓝 v, u ∈ G → u = v := by
  refine and_congr_right fun hv ↦ ?_
  rw [Filter.Eventually,Metric.mem_nhds_iff]
  apply exists_congr
  intro r
  apply and_congr_right
  intro hr
  rw [Real.ball_eq_Ioo]
  constructor
  · intro h u hu hu'
    exact mem_singleton_iff.mp (h ▸ (show u ∈ G ∩ Ioo (v-r) (v+r) from ⟨hu',hu⟩))
  intro h
  exact Subset.antisymm (fun _ hu ↦ h hu.2 hu.1)
    (singleton_subset_iff.mpr ⟨hv,sub_lt_self _ hr,lt_add_of_pos_right _ hr⟩)

/-- Proposition 6.8 (prop:return, eq:return-radial-count). Use the
one-coordinate case of the isolated point bound, transporting
the local uniqueness condition through the scalar coordinate. -/
theorem iso_uniform {m : ℕ} {S : OMinimal} {B : Point m → Set ℝ} (hd : ScalarFamily S B) :
    ∃ n : ℕ+, ∀ x, (iso (B x)).encard ≤ n.val := by
  let G := fun x ↦ {z : Point 1 | z 0 ∈ B x}
  obtain ⟨n,h⟩ := point_uniform (B := G) one_pos
    (hd.test (Nat.succ_pos _) (first m 1) (second m 1 0))
  refine ⟨n,?_⟩
  intro x
  have hi : Function.Injective singletonCoord := fun _ _ he ↦
    congrArg (fun z : Point 1 ↦ z 0) he
  rw [← hi.encard_image]
  refine le_trans (encard_mono ?_) (h x)
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨ht,h'⟩ := mem_iso.mp ht
  have hc : Continuous (fun z : Point 1 ↦ z 0) := PiLp.continuous_apply _ _ _
  refine ⟨ht,?_⟩
  filter_upwards [(hc.tendsto (singletonCoord t)).eventually h'] with z hz hu
  ext i
  rw [Fin.fin_one_eq_zero i]
  exact hz hu

#print axioms iso
#print axioms mem_iso
#print axioms iso_uniform

end DefinableGradient.Polar.Exclusion
