module

public import DefinableGradient.TangentOriginalFlow

/-! # Convergence and variation on tails of oriented intervals -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.Observations.Tangent
open Time Formula Minimum OMinimal

variable {J : Set ℝ} {n : ℕ}

/-- Corollary 8.7 (nri:unit-tangent). Each oriented upper tail
belongs to the right endpoint filter. -/
theorem tail (ho : IsOpen J) {a : ℝ} (ha : a ∈ J) :
    ∀ᶠ r in endFilter J, r ∈ J ∩ Ioi a := by
  obtain ⟨b,hb,hab⟩ := Clock.later ho ha
  let : Nonempty J := ⟨⟨a,ha⟩⟩
  exact eventually_map.mpr (eventually_atTop.2 ⟨⟨b,hb⟩,fun r hr ↦
    ⟨r.property,hab.trans_le (show b ≤ r.val from hr)⟩⟩)

#print axioms tail

/-- Corollary 8.7 (nri:unit-tangent). A property at the upper
endpoint gives a cutoff in J. -/
theorem cutoff (hne : J.Nonempty) {P : ℝ → Prop} (h : ∀ᶠ r in endFilter J, P r) :
    ∃ a ∈ J, ∀ r ∈ J ∩ Ioi a, P r := by
  let : Nonempty J := hne.to_subtype
  obtain ⟨a,ha⟩ := eventually_atTop.mp (eventually_map.mp h)
  exact ⟨a,a.property,fun r hr ↦ ha ⟨r,hr.1⟩ (show a.val ≤ r from le_of_lt hr.2)⟩

#print axioms cutoff

/-- Corollary 8.7 (nri:unit-tangent). Write a vanishing norm in
terms of convergence in the ambient normed space. -/
theorem converges {E : Type} [NormedAddCommGroup E] (ho : IsOpen J) (hne : J.Nonempty)
    {f : ℝ → E} {e : E} :
    EndZero J (fun r ↦ ‖f r - e‖) ↔ Tendsto f (endFilter J) (𝓝 e) := by
  rw [Metric.tendsto_nhds]
  simp only [dist_eq_norm]
  constructor
  · intro h δ hδ
    obtain ⟨a,ha,hh⟩ := h δ hδ
    exact (tail ho ha).mono hh
  · exact fun h δ hδ ↦ cutoff hne (h δ hδ)

#print axioms converges

/-- Corollary 8.7 (nri:unit-tangent), eq:obs-unit. Variation
depends only on the values of the map on the tail. -/
theorem variation_congr {f g : ℝ → Point n} (h : EqOn f g J) :
    totalVariation J f = totalVariation J g := by
  have hs (m : ℕ+) (t : ℕ → ℝ) (ht : ∀ i ≤ m.val, t i ∈ J) :
      ∑ i ∈ Finset.range m.val, ‖f (t (i + 1)) - f (t i)‖ =
      ∑ i ∈ Finset.range m.val, ‖g (t (i + 1)) - g (t i)‖ := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [h (ht (i+1) hi'),h (ht i hi'.le)]
  unfold totalVariation
  congr 2
  ext u
  constructor
  · rintro ⟨m,t,ht,hl,rfl⟩
    exact ⟨m,t,ht,hl,congrArg _ (hs m t ht)⟩
  rintro ⟨m,t,ht,hl,rfl⟩
  exact ⟨m,t,ht,hl,congrArg _ (hs m t ht).symm⟩

#print axioms variation_congr

end DefinableGradient.Observations.Tangent
