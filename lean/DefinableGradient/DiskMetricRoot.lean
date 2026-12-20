module

public import DefinableGradient.JetOriginal

/-! # Comparison of the two root constructions -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.DiskMetric
open Matrix OMinimal Formula Minimum

variable (C : Anchored)

/-- Lemma 3.16 (lem:disk-metric, eq:disk:other-root), apply the
root and estimate clauses of Lemma 3.13 to the specified width jet. -/
theorem other_root :
    ∃ V ∈ C.family, IsOpen V ∧ ∃ φ : Point C.m × Point C.k → Point C.m,
      (ContDiffOn ℝ 2 φ (V ×ˢ C.D) ∧ MapsTo φ (V ×ˢ C.D) C.U ∧ DefPairMap C.S (V ×ˢ C.D) φ) ∧
      (∀ y ∈ V, ∀ z ∈ C.D,
        ProfileJet.roots C.toDisk y (C.a y) (gradient C.a y) z = {φ (y, z)}) ∧
      ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ F ∈ C.family, F ⊆ V ∧ ∀ y ∈ F, ∀ z ∈ C.D,
        (C.a y)⁻¹ * (‖φ (y, z) - y‖ + ‖fderiv ℝ (fun v ↦ φ (y, v)) z‖) +
        ‖fderiv ℝ (fun u ↦ φ (u, z)) y - 1‖ ≤ ε := by
  let ι := fun p : Point C.m × Point C.k × Point C.m ↦
    (p.1,C.a p.1,gradient C.a p.1,p.2.1,p.2.2)
  obtain ⟨_,_,V,hV,ho,φ,θ,Λ,h⟩ :=
    change_base_original C.toDisk ι (fun _ _ _ _ _ ↦ rfl)
  obtain ⟨hp,_,_,hr,_,_,_,_,_,_,_,_,he,_⟩ := h
  refine ⟨V,hV,ho,φ,hp,hr,?_⟩
  intro ε hε
  obtain ⟨F,hF,hsub,hb⟩ := he ε hε
  exact ⟨F,hF,hsub,fun y hy z hz ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans (hb y hy z hz)⟩

/-- Lemma 3.16 (lem:disk-metric). Both specified
branches solve the same singleton equation on the common open domain. -/
theorem same_root {V} (hV : V ∈ C.family) (ho : IsOpen V)
    {φ : Point C.m × Point C.k → Point C.m}
    (hr : ∀ y ∈ V, ∀ z ∈ C.D,
      ProfileJet.roots C.toDisk y (C.a y) (gradient C.a y) z = {φ (y, z)}) :
    C.W ∩ V ∈ C.family ∧ ∀ y ∈ C.W ∩ V, ∀ z ∈ C.D,
      C.b (y, z) = φ (y, z) ∧ fderiv ℝ C.b (y, z) = fderiv ℝ φ (y, z) ∧
      fderiv ℝ (fun x ↦ C.b (x, z)) y = fderiv ℝ (fun x ↦ φ (x, z)) y ∧
      fderiv ℝ (fun v ↦ C.b (y, v)) z = fderiv ℝ (fun v ↦ φ (y, v)) z := by
  have hb (y) (hy : y ∈ C.W ∩ V) (z) (hz : z ∈ C.D) : C.b (y,z) = φ (y,z) :=
    singleton_eq_singleton_iff.mp (((C.branch _ hy.1 _ hz).2).symm.trans (hr y hy.2 z hz))
  have h₁ := C.baseW.2.inter ho
  have h₂ : IsOpen C.D := by rw [C.disk]; exact Metric.isOpen_ball
  refine ⟨C.toWidth.complete_family.inter_mem C.baseW.1 hV,fun y hy z hz ↦
    ⟨hb y hy z hz,?_,?_,?_⟩⟩
  · apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [(h₁.prod h₂).mem_nhds (show (y,z) ∈ (C.W ∩ V) ×ˢ C.D from ⟨hy,hz⟩)]
      with p hp using hb p.1 hp.1 p.2 hp.2
  · apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [h₁.mem_nhds hy] with x hx using hb x hx z hz
  · apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [h₂.mem_nhds hz] with v hv using hb y hy v hv

#print axioms other_root
#print axioms same_root

end DefinableGradient.NormalChart.DiskMetric
