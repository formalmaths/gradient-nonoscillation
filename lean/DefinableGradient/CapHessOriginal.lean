module

public import DefinableGradient.CapHessRetained

/-! # Boundary sections of the two sign tests -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Cap
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp

/-- Lemma 5.16 (lem:cap-hessian). Boundary sections of the two sign tests. -/
theorem cap_hessian_original : CapHessianStatement := by
  intro S n ρ Y θ U 𝓣 O D G B μ ν N N' Θ V H
  refine ⟨Boundary.fibers H,sign_disjoint H,?_⟩
  obtain ⟨E,he,hf,h⟩ := Boundary.boundaries H
  have ho := (H.family.members _ H.mem).2
  obtain ⟨F,hF,hp,h'⟩ := Boundary.partition ho he hf
  obtain ⟨_,W,hw,hi⟩ := Boundary.retained H.family H.openO H.mem hF hp (fun W hw ↦ (h' W hw).1)
  obtain ⟨hd,q,f,hg,hc,hs⟩ := h' W hw
  have hsub := (hp.1 W hw).1
  obtain ⟨hdef,hsm⟩ := Boundary.collect_sections (S.interior_def hd) hg
    (fun i ↦ (hc i).mono interior_subset)
  refine ⟨interior W,hi,isOpen_interior,interior_subset.trans hsub,q,
    fun y ↦ toLp 2 (fun i ↦ f i y),hdef,hsm,?_⟩
  intro y hy
  obtain ⟨hm,hr⟩ := hs y (interior_subset hy)
  rw [h y (hsub (interior_subset hy))] at hr
  refine ⟨fun i ↦ ?_,hr.symm,hm⟩
  have hmem : f i y ∈ range (fun i ↦ f i y) := mem_range_self i
  rw [hr] at hmem
  exact hmem.2

#print axioms cap_hessian_original

end DefinableGradient.Cap
