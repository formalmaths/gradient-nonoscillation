module

public import DefinableGradient.SphereFieldSmall

/-! # Selection by clearance and the small parameter -/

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

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-small). The base position
tends to zero. The radial restriction is imposed in the polar family. -/
theorem position_member :
    {y ∈ C.polarDomain | ‖C.P (fstCoord C.m 1 y)‖ < C.ε / 2} ∈ C.polarFamily := by
  have hr := half_pos C.flow.hε.1
  have h := (exterior_original C).1
  have hd := Barrier.NoReturn.restricted_preimage (dim C.m C.k).pos
    (Barrier.NoReturn.position C.toNormal).2 (C.S.defBall (n := dim C.m C.k) 0 hr)
  refine ⟨sep_subset _ _,?_,h.1.upward (h.1.inter h.2.2.1 (C.inclusion (C.limit _ hr))) ?_
    (inter_subset_left.trans (h.1.domain h.2.2.1))⟩
  · apply iff_test ((show Test C.S (fun y ↦ y ∈ C.polarDomain) from
      (PolarTests.domain_data C).2).conj (BlockRanks.ReducedChart.tuple_mem (first C.m 1) hd))
    intro y
    apply and_congr_right
    intro hy
    simp only [mem_inter_iff,mem_preimage,Metric.mem_ball,dist_zero_right,hy.1,true_and]
  rintro t ⟨ht,_,hv⟩
  have hb := (C.tube.1 (C.coords t ht.1).1).1
  refine ⟨ht,(PolarTests.point_mem C _ _).mpr ⟨hb,ht.2⟩,?_⟩
  rw [Data.Q,fstCoord_concat]
  rwa [Function.comp_apply,sub_zero] at hv

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-small). In positive
base dimension apply clearance with the singleton wall at the origin. -/
theorem separated {θ : ℝ} (hθ : 1 ≤ θ) :
    ∃ E ∈ C.polarFamily, ∀ y ∈ E, 0 < C.m → θ * y (Fin.last C.m) ≤ ‖fstCoord C.m 1 y‖ := by
  by_cases hm : 0 < C.m
  · let : Nonempty (Fin C.m) := ⟨⟨0,hm⟩⟩
    have hw : IsWall C.S ({0} : Set (Point C.m)) :=
      ⟨singleton_nonempty _,isClosed_singleton,C.S.defSingleton (n := ⟨C.m,hm⟩) 0,
        Boundary.small_of_interior _ (interior_singleton _)⟩
    have hp := zero_lt_one.trans_le hθ
    have hc := C.clearance _ hw θ⁻¹ (inv_pos.mpr hp)
    let E := {y ∈ C.polarDomain | θ * y (Fin.last C.m) ≤ ‖fstCoord C.m 1 y‖}
    have h := (exterior_original C).1
    refine ⟨E,⟨sep_subset _ _,?_,h.1.upward (h.1.inter h.2.2.1 (C.inclusion hc)) ?_
      (inter_subset_left.trans (h.1.domain h.2.2.1))⟩,fun _ hy _ ↦ hy.2⟩
    · let r := (Formula.const θ).mul (coord (Fin.last C.m))
      apply iff_test ((show Test C.S (fun y ↦ y ∈ C.polarDomain) from
        (PolarTests.domain_data C).2).conj ((r.mul r).le (first C.m 1).sq C.S))
      intro y
      apply and_congr_right
      intro hy
      rw [← sq,(sq_le_sq₀ (mul_nonneg hp.le hy.2.le) (norm_nonneg _))]
    rintro t ⟨ht,_,hv⟩
    have hb := (C.tube.1 (C.coords t ht.1).1).1
    refine ⟨ht,(PolarTests.point_mem C _ _).mpr ⟨hb,ht.2⟩,?_⟩
    have he : C.Q t (Fin.last C.m) = C.ρ t := Fin.append_right _ _ (0 : Fin 1)
    rw [he,Data.Q,fstCoord_concat,(C.radii.2.2 _ ht.1).2]
    rw [Metric.infDist_singleton,dist_zero_right,lt_inv_mul_iff₀ hp] at hv
    exact hv.le
  exact ⟨_,radius_member C one_pos,fun _ _ h ↦ (hm h).elim⟩

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-small). Choose W before
the tolerance in part (v). -/
theorem choose_W {θ l : ℝ} (hθ : 1 ≤ θ) (hl : 1 ≤ l) :
    ∃ W ∈ C.polarFamily, W ⊆ smallDomain C ∧ ∀ y ∈ W,
      ‖C.P (fstCoord C.m 1 y)‖ ≤ C.ε / 2 ∧ 2 * l * alpha C y ≤ 1 ∧
        (0 < C.m → θ * y (Fin.last C.m) ≤ ‖fstCoord C.m 1 y‖) := by
  have hp : 0 < 2 * l := by linarith
  obtain ⟨V,hv,h⟩ := alpha_small C (one_div_pos.mpr hp)
  obtain ⟨E,he,hs⟩ := separated C hθ
  have hf := PolarTests.complete C
  refine ⟨_,hf.inter_mem (radius_member C one_pos)
    (hf.inter_mem (position_member C) (hf.inter_mem hv he)),inter_subset_left,?_⟩
  rintro y ⟨_,hp',hy,hy'⟩
  exact ⟨hp'.2.le,(le_div_iff₀' hp).mp (h y hy),hs y hy'⟩

#print axioms position_member
#print axioms separated
#print axioms choose_W

end DefinableGradient.Polar.Comparison
