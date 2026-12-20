module

public import DefinableGradient.SphereFieldDiagonal

/-! # The small radial coordinate in the polar family -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Comparison
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {n : ℕ} {u : Point n → Point (C.m + 1)} {z : Point n → Point C.k}
  {p : Point (C.m + 1) × Point C.k}

/-- Lemma 4.7 (lem:sphere-field, it:sphere-data). Restrict to any
positive radius bound using convergence of the normal coordinate on
the original time filter. -/
theorem radius_member {r : ℝ} (hr : 0 < r) :
    {y ∈ C.polarDomain | y (Fin.last C.m) < r} ∈ C.polarFamily := by
  have h := (exterior_original C).1
  refine ⟨sep_subset _ _, (show Test C.S (fun y ↦ y ∈ C.polarDomain) from
    (PolarTests.domain_data C).2).conj ((coord (Fin.last C.m)).lt (Formula.const r) C.S),
    h.1.upward (h.1.inter h.2.2.1 (C.inclusion (C.vanishing r hr))) ?_
      (inter_subset_left.trans (h.1.domain h.2.2.1))⟩
  rintro t ⟨ht,_,hv⟩
  rw [sub_zero] at hv
  have hq := (PolarTests.point_mem C _ _).mpr
    (And.intro (C.tube.1 (C.coords t ht.1).1).1 (show 0 < C.ρ t from ht.2))
  have he : C.Q t (Fin.last C.m) = C.ρ t := Fin.append_right _ _ (0 : Fin 1)
  exact ⟨ht,hq,he.trans_lt (((C.radii.2.2 t ht.1).2).trans_lt
    ((chart_second_bound _ _).trans_lt hv))⟩

/-- Lemma 4.7 (lem:sphere-field). The truncated domain belongs to
the polar family and the radial function is little-o of one. -/
theorem radius_small :
    smallDomain C ∈ C.polarFamily ∧
    FamilyLittleO (m := ⟨C.m + 1,Nat.succ_pos _⟩) (n := 0) C.polarFamily C.polarDomain
      L.a (fun _ ↦ 1) := by
  refine ⟨radius_member C one_pos,?_⟩
  intro ε hε
  refine ⟨_,radius_member C hε,?_⟩
  intro y hy hv
  change ‖L.a y‖ ≤ ε * 1
  rw [mul_one,L.radius _ hy,Real.norm_of_nonneg (show 0 ≤ y _ from hy.2.le)]
  exact hv.2.le

#print axioms radius_member
#print axioms radius_small

end DefinableGradient.Polar.Comparison
