module

public import DefinableGradient.AngularCost
public import DefinableGradient.ArcDef

/-! # The limiting angular cost excludes an initial interval -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace DefinableGradient.Barrier
open OMinimal
variable {S : OMinimal} {k : ℕ+} {G : Point k → ℝ} {a A : ℝ}

/-- Lemma 2.56 (nri:s2:angular-cost), use the two tangent identities
along the selected horizontal slice and then take the vertical limit. -/
theorem angular_lower_bound (ha : 0 < a) (v : ℝ → ℝ → Point k) (h' : Point k)
    (hd : ∀ᶠ r in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (fun t ↦ v t r) a ∧
      DifferentiableAt ℝ G (r • v a r) ∧
      (∀ᶠ t in 𝓝 a, ‖v t r‖ = 1 ∧ G (r • v t r) = -r ^ 2 / t) ∧
      ‖gradient G (r • v a r) - ⟪v a r, gradient G (r • v a r)⟫ • v a r‖ <
        r * Real.sqrt A * a⁻¹)
    (hl : Tendsto (fun r ↦ deriv (fun t ↦ v t r) a) (𝓝[>] 0) (𝓝 h')) :
    1 ≤ a * Real.sqrt A * ‖h'‖ := by
  apply angular_cost_limit _ hl
  filter_upwards [hd,self_mem_nhdsWithin] with r hh hr
  have hp : 0 < r := hr
  obtain ⟨hort,hlevel⟩ := angular_tangent ha hp hh.1 hh.2.1 hh.2.2.1
  exact (angular_cost _ _ _ hp ha hort hlevel hh.2.2.2).2.2

/-- Lemma 2.56 (nri:s2:angular), apply the original 2.54 to the bounded
definable curve on a proposed initial interval, using g(a)=a h(a).
Its vanishing scaled derivative contradicts the positive angular cost. -/
theorem no_initial_angular_interval {V : Set (Point 1)} {h : Point 1 → Point k}
    (hf : S.DefMap V h) (hunit : ∀ x ∈ V, ‖h x‖ = 1)
    (hcost : ∀ a : ℝ, singletonCoord a ∈ V → 1 ≤ a * Real.sqrt A * ‖deriv (h ∘ singletonCoord) a‖)
    {η : ℝ} (hη : 0 < η) (hsub : Ioo 0 η ⊆ singletonCoord ⁻¹' V) : False := by
  let f := h ∘ singletonCoord
  have hbd : Bornology.IsBounded (f '' Ioo 0 η) := by
    apply (Metric.isBounded_closedBall (x := 0) (r := 1)).subset
    rintro _ ⟨a,ha,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (hunit _ (hsub ha)).le
  have hdef : S.DefMap (singletonCoord '' Ioo 0 η) (fun z ↦ f (z 0)) := by
    have heq : (fun z : Point 1 ↦ f (z 0)) = h := by
      funext z
      exact congrArg h (by ext i; rw [Fin.fin_one_eq_zero i]; rfl)
    rw [heq]
    exact S.defMap_subset one_pos k.pos hf (Arc.real_range S (convex_Ioo _ _))
      (image_subset_iff.mpr hsub)
  obtain ⟨_,_,z,_,hl⟩ := Unary.unary_original S k η hη f hbd hdef (fun a ↦ a • f a) (by simp)
  have hlim : Tendsto (fun s : ℝ ↦ s * ‖deriv f s‖) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero' _ _ hl
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_nonneg (show 0 < s from hs).le (norm_nonneg _)
    · exact Eventually.of_forall fun s ↦ by
        linarith [norm_nonneg (f s - z),norm_nonneg (deriv (fun a ↦ a • f a) s - z)]
  have he : Tendsto (fun s : ℝ ↦ Real.sqrt A * (s * ‖deriv f s‖)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := Real.sqrt A)).mul hlim
  apply one_pos.not_ge (ge_of_tendsto he ?_)
  filter_upwards [Ioo_mem_nhdsGT hη] with s hs
  calc
    (1 : ℝ) ≤ s * Real.sqrt A * ‖deriv f s‖ := hcost _ (hsub hs)
    _ = _ := by ring

#print axioms angular_lower_bound
#print axioms no_initial_angular_interval
end DefinableGradient.Barrier
