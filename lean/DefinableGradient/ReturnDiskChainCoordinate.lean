module

public import DefinableGradient.ReturnDiskChainLabel

/-! # Horizontal and radial derivatives of a label -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.DiskWork
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

variable (C : Comparison) {V : Set (Point C.m)} {e : Point C.m × ℝ → ℝ}
  {σ : Point C.m × ℝ → Point C.k} {D : Set (Point C.m × ℝ)}
local notation "T₀" => Ioo (0 : ℝ) 1

/-- Lemma 6.5 (lem:return-work, eq:return-chain). The identity base
derivative gives the q term. The position differential contributes
the transposed derivative of σ. Its vertical direction gives the
corresponding scalar identity from the same chain rule. -/
theorem label_chain (he : ContDiffOn ℝ 2 e (V ×ˢ T₀))
    (hd : Cap.DefGraph C.S (V ×ˢ T₀) (singletonCoord ∘ e))
    (hm : ∀ y ∈ V, ∀ t ∈ T₀, (y, e (y, t)) ∈ C.E)
    (hp : ∀ y ∈ V, ∀ t ∈ T₀, 0 < deriv (fun w ↦ e (y, w)) t)
    (hσ : ∀ y ∈ V, ∀ t ∈ T₀, σ (y, t) = C.σ (y, e (y, t)))
    (hs : D ⊆ V ×ˢ T₀) (ho : IsOpen D) (hdD : DefProduct C.S D)
    (hf : ContDiffOn ℝ 1 (fun z ↦ C.f (z.1, e z)) D) :
    ∀ y t, (y, t) ∈ D → Levels.Chain C.toProfile e σ y t (e (y, t)) := by
  have hm' (z) (hz : z ∈ D) := hm z.1 (hs hz).1 z.2 (hs hz).2
  have hσ' (z) (hz : z ∈ D) := hσ z.1 (hs hz).1 z.2 (hs hz).2
  have hg : Cap.DefGraph C.S D (singletonCoord ∘ e) :=
    graph_iff.mpr (C.S.defMap_subset (Nat.succ_pos _) one_pos
      (graph_iff.mp hd) hdD (image_mono hs))
  have hc : ContDiffOn ℝ 1 e D := (he.mono hs).of_le (by norm_num)
  have hσc : ContDiffOn ℝ 1 σ D := hf.fst.congr fun z hz ↦
    (hσ' z hz).trans (congrArg Prod.fst (C.selected _ (hm' z hz))).symm
  intro y t ht
  have hde := (hc.contDiffAt (ho.mem_nhds ht)).differentiableAt one_ne_zero
  have hds := (hσc.contDiffAt (ho.mem_nhds ht)).differentiableAt one_ne_zero
  have hh := label_derivative C ho hdD hc hg hm' hf hσ' (y,t) ht
  refine ⟨hp y (hs ht).1 t (hs ht).2,?_,EnergyBands.horizontal C.toProfile ?_⟩
  · have h₀ := hh (0,1)
    rw [EnergyBands.vertical hde,EnergyBands.vertical hds] at h₀
    simpa only [inner_zero_right,zero_add] using h₀
  · intro d
    have h₁ := hh (d,0)
    rw [EnergyBands.at_fixed hde,EnergyBands.at_fixed hds] at h₁
    exact h₁

#print axioms label_chain

end DefinableGradient.Return.DiskWork
