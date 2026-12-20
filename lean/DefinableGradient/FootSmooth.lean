module

public import DefinableGradient.FootDet

/-! # Twice continuous differentiability of the three coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

variable (C : Disk) (ψ : Point C.m × Point C.k → Point C.m)

/-- Lemma 3.13 (nri:glorder:dual), the C² regularity of the chart
on T follows from the frame and graph regularity. -/
theorem chart_smooth : ContDiffOn ℝ 2 C.Φ C.T := by
  have hm : MapsTo Prod.fst C.T C.U := fun _ hx ↦ (C.tube.1 hx).1
  have hp := (Barrier.NoReturn.position C.toNormal).1.comp contDiffOn_fst hm
  have hn := C.smoothN.comp contDiffOn_fst hm
  exact (hp.add ((chartAction.contDiff.comp_contDiffOn hn).clm_apply contDiffOn_snd)).congr
    (fun x hx ↦ C.expression x hx)

/-- Lemma 3.13 (nri:glorder:dual), regularity of b, θ and Λ, using the
product rule and composition on the specified domains. -/
theorem coordinate_smooth {W : Set (Point C.m)} (hw : W ⊆ C.U)
    (hc : ContDiffOn ℝ 2 ψ (W ×ˢ enlarged C)) {A} (hs : A ⊆ W)
    (hm : MapsTo (theta C ψ) (A ×ˢ C.D) C.T) :
    ContDiffOn ℝ 2 (phi C ψ) (A ×ˢ C.D) ∧
    ContDiffOn ℝ 2 (theta C ψ) (A ×ˢ C.D) ∧
    ContDiffOn ℝ 2 (C.Φ ∘ theta C ψ) (A ×ˢ C.D) := by
  have hp := (phi_regular C ψ hw hc).mono (Set.prod_mono hs (disk_subset C))
  have hf : MapsTo Prod.fst (A ×ˢ C.D) C.U := fun _ hx ↦ hw (hs hx.1)
  have ha := (C.width.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp contDiffOn_fst hf
  have ht : ContDiffOn ℝ 2 (theta C ψ) (A ×ˢ C.D) := hp.prodMk (ha.smul contDiffOn_snd)
  exact ⟨hp,ht,(chart_smooth C).comp ht hm⟩

#print axioms chart_smooth
#print axioms coordinate_smooth

end DefinableGradient.NormalChart.Foot
