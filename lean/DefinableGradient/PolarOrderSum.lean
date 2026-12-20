module

public import DefinableGradient.PolarOrderConstant

/-! # Finite intersections and convergence of the limiting work sum -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.ExteriorOrder
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {O : Set (Point (C.m + 1))} {s t : ℝ}

open Levels
variable {E : Set (Point (C.m + 1))} {θ : Point (C.m + 1) × ℝ → ℝ} {u : ℝ}

variable {r : ℕ} {π μ : Fin r → Point (C.m + 1) × ℝ → ℝ}
    {w : Point (C.m + 1) × ℝ → ℝ} {d : Fin r → ℝ → ℝ}

/-- Theorem 4.8 (nri:polar). The continuous sum Λ of the limiting
primitives ignores the last coordinate. -/
def total (d : Fin r → ℝ → ℝ) (x : Point (r + 1)) := ∑ i, d i (x i.castSucc)

/-- Theorem 4.8 (nri:polar). Λ is constant on Γ. Compactness
excludes a persistent closed set on which Λ stays away from α. -/
theorem sum_limit (hE : E ∈ family C)
    (hp : ∀ i, MapsTo (π i) (E ×ˢ univ) (Icc 0 1))
    (hcut : ∀ (i : Fin r) (s t : ℝ), s ∈ Ioo 0 1 → t ∈ Ioo 0 1 → s < t → d i s < d i t →
      {b ∈ times C E | labels C π b i.castSucc ≤ t} ∈ C.exterior ∨
      {b ∈ times C E | s ≤ labels C π b i.castSucc} ∈ C.exterior)
    (hd : ∀ i, ContinuousOn (d i) (Icc 0 1))
    (hm : ∀ i, MonotoneOn (d i) (Icc 0 1)) :
    ∃ α : ℝ, HasLimit C.exterior (times C E) (total d ∘ labels C π) α := by
  classical
  obtain ⟨ht, hmap, ⟨z, hz⟩, _, _⟩ := cluster_data C hE hp
  let α := total d z
  have he : ∀ x ∈ cluster C E (labels C π), total d x = α := by
    intro x hx
    exact Finset.sum_congr rfl (fun i _ ↦ constant C hE hp hcut hd hm hx hz i)
  have hc : ContinuousOn (total d) (cube r) := by
    apply continuousOn_finsetSum
    intro i _
    exact (hd i).comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i.castSucc).continuousOn
      (fun _ hx ↦ hx i.castSucc)
  refine ⟨α, ?_⟩
  intro ε hε
  let S := cube r ∩ total d ⁻¹' (Metric.ball α ε)ᶜ
  have hk : IsCompact S := (compact_cube r).of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed (compact_cube r).isClosed Metric.isOpen_ball.isClosed_compl)
    inter_subset_left
  let F := fun B : C.exterior ↦ closure (labels C π '' (B.val ∩ times C E))
  have hdis : Disjoint S (⋂ B, F B) := by
    apply disjoint_left.mpr
    intro x hx h
    apply hx.2
    exact (he x h).symm ▸ Metric.mem_ball_self hε
  obtain ⟨s, hs⟩ := hk.elim_finite_subfamily_closed F (fun _ ↦ isClosed_closure) hdis
  have hf := (exterior_original C).1.1
  obtain ⟨H, hH, hsub, hB⟩ :=
    hf.restrictFinite ht (fun B : C.exterior ↦ B.val) (fun B ↦ B.property) s
  refine hf.upward hH ?_ ((sep_subset _ _).trans (hf.domain ht))
  intro t h
  refine ⟨hsub h, ?_⟩
  rw [← dist_eq_norm]
  by_contra hn
  apply disjoint_left.mp hs (show labels C π t ∈ S from ⟨hmap (hsub h), hn⟩)
  exact mem_iInter₂.mpr fun B h' ↦ subset_closure
    (mem_image_of_mem _ ⟨hB B h' h, hsub h⟩)

#print axioms total
#print axioms sum_limit

end DefinableGradient.Polar.ExteriorOrder
