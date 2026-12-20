module

public import DefinableGradient.WorkOrderFinish

/-! # Completed work on full energy levels -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels
open Matrix OMinimal Formula Minimum NormalChart Cover

open WorkOrder

set_option maxHeartbeats 1000000 in
-- Transport the selected band data through the dependent reserve construction.
/-- Theorem 3.32 (nri:tilted:order). Completed work on the full levels.
All fifteen conclusions use the same restriction V. -/
theorem work_order_original : WorkOrderStatement := by
  intro C M hm
  obtain ⟨U,hU,ho,_,r,s,α,β,g,e,σ,τ,hA,hg,hp,hb,hc,ht⟩ := select_bands C
  have hσ (i) := And.intro (hA i).2.2.2.2.2.1
    (And.intro (hA i).2.2.2.2.2.2.1 (hA i).2.2.2.2.2.2.2.2)
  obtain ⟨W,hW,hw,hs,p,ρ,hρ,hfirst⟩ := position_packet C hU ho hm σ τ hσ
    (fun j ↦ ⟨(hg j).2.1,(hg j).2.2.1,(hg j).2.2.2.2⟩)
    (fun i y h t h' ↦ ((hc i).2 y h t h').2.1)
  obtain ⟨Y,hY,hy,hsub,n,j,_,hj,hdom,hsmall⟩ := amplify C (p := p) hW hw hρ
  have hYU := hsub.trans hs
  have hd := (C.family.members _ hY).2
  have hrows (y) (h : y ∈ Y) (c) (v) (hv : v ∈ Ioo (0 : ℝ) 1) :=
    (hfirst y (hsub h) c v hv).trans (hdom y h c)
  have hψ : ∀ y ∈ Y, ∀ c, ‖fderiv ℝ C.ψ y c‖ ≤ ‖fderiv ℝ j y c‖ := by
    intro y h c
    exact (row_parts (norm_nonneg _) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      (hrows y h c (1/2) (by constructor <;> norm_num))).1
  let D := reserve C Y hY hy n j hj hψ
  have hband (i) (y) (h : y ∈ Y) (v) (hv : v ∈ Ioo (0 : ℝ) 1) :=
    (hc i).2 y (hYU h) v hv
  have H := WorkOrder.finish D (α := α) (β := β) (g := g) (e := e) (σ := σ) (τ := τ) hm
    (fun y h ↦ hp y (hYU h)) (fun y h ↦ hb y (hYU h))
    (fun i ↦ ⟨(hA i).1.continuousOn.mono hYU,(hA i).2.1.continuousOn.mono hYU⟩)
    (fun i ↦ ⟨C.S.defMap_subset C.m.pos one_pos (hA i).2.2.1 hd hYU,
      C.S.defMap_subset C.m.pos one_pos (hA i).2.2.2.1 hd hYU⟩)
    (fun i ↦ (hA i).2.2.2.2.1.mono (prod_mono_left hYU))
    (fun i ↦ restrict_graph C.m.pos one_pos hd hYU (hA i).2.2.2.2.2.2.2.1)
    (fun i ↦ ⟨(hσ i).1.mono (prod_mono_left hYU),
      (hσ i).2.1.mono_left (prod_mono_left hYU),
      restrict_graph C.m.pos C.k.pos hd hYU (hσ i).2.2⟩)
    (fun i ↦ (hc i).1.mono (prod_mono_left hYU))
    (fun i y h v hv ↦ ⟨(hband i y h v hv).1,(hband i y h v hv).2.1,
      (hband i y h v hv).2.2 _ rfl⟩)
    (fun i ↦ (hg i).1.mono hYU)
    (fun i y h E hE ↦ ((ht i).2 y (hYU h) E hE).2) hrows
    (fun ε hε ↦ by
      obtain ⟨A,hA',hAY,h⟩ := hsmall ε hε
      exact ⟨A,hA',hAY,fun y ha c v hv ↦
        (hfirst y (hsub (hAY ha)) c v hv).trans (h _ ha c)⟩)
  obtain ⟨V,hV,hopen,q,R,hR,l,d,H'⟩ := H
  let v := fun i ↦ label (α i) (β i) (e i)
  let f := fun i ↦ WorkOrder.kernel D (e i)
  exact ⟨V,hV,hopen,n,q,r,s,R,hR,j,l,work f v,e,v,f,d,H'⟩

#print axioms work_order_original

end DefinableGradient.Levels
