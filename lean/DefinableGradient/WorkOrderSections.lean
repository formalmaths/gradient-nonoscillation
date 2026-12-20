module

public import DefinableGradient.WorkOrderConvergence

/-! # Limits of work on arbitrary definable sections -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Reserve) {V W : Set (Point C.m)} {r : ℕ} {M : ℝ}
    {e f v : Fin r → Point C.m × ℝ → ℝ} {d : Fin r → ℝ → ℝ}

open Choice EnergyBands

/-- Theorem 3.32 (nri:tilted:order, eq:work-limit).
Lemma 3.5 on one definable inverse label along an arbitrary
definable section. The closed interval contains the limit. -/
theorem section_label (hw : W ∈ C.T) (hs : W ⊆ V)
    {u : Point C.m × ℝ → ℝ} (hu : MapsTo u (V ×ˢ univ) (Icc 0 1))
    (hd : Cap.DefGraph C.S (V ×ˢ univ) (singletonCoord ∘ u))
    {E : Point C.m → ℝ} (hE : C.S.DefScalar W E) :
    ∃ a ∈ Icc (0 : ℝ) 1, Tendsto (fun y ↦ u (y,E y)) (along C) (𝓝 a) := by
  let b := fun y ↦ (y,E y)
  have hid : C.S.DefMap W id := by
    apply map_of_test
    exact ((first _ _).mem (Nat.add_pos_left C.m.pos _) C.m.pos
      (C.family.members _ hw).2).conj ((second _ _).eq (first _ _) C.S)
  have hp := ChainRule.parameter_def C.toProfile (p := C.m) (b := b) hid hE (fun _ _ ↦ rfl)
  have hmap : MapsTo b W (V ×ˢ univ) := fun _ h ↦ ⟨hs h,trivial⟩
  have h : C.S.DefMap W (singletonCoord ∘ u ∘ b) := by
    have h' := RankAux.compose_def (Nat.succ_pos _) hp (graph_iff.mp hd)
      (fun _ hy ↦ mem_image_of_mem Cap.pair (hmap hy))
    simpa only [Function.comp_def,read_pair] using h'
  have hh : Bornology.IsBounded ((singletonCoord ∘ u ∘ b) '' W) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    have hv := hu (hmap hx)
    change ‖Barrier.scalarIsometry (u (b x))‖ ≤ 1
    rw [Barrier.scalarIsometry.norm_map,Real.norm_of_nonneg hv.1]
    exact hv.2
  obtain ⟨p,hp'⟩ := C.family.convergence (q := 1) hw _ hh h
  have hl : Tendsto (fun y ↦ u (y,E y)) (along C) (𝓝 (p 0)) :=
    (EuclideanSpace.proj 0 : Point 1 →L[ℝ] ℝ).continuous.continuousAt.tendsto.comp
      ((family_limit_iff C hw).mp hp')
  have := proper C
  exact ⟨p 0,isClosed_Icc.mem_of_tendsto hl ⟨_,hw,fun _ hx ↦ hu (hmap hx)⟩,hl⟩

/-- Theorem 3.32 (nri:tilted:order, eq:work-limit).
Uniform convergence and the triangle inequality allow a moving
argument of the primitive. No definability of the primitive is used. -/
theorem section_primitive {g : Point C.m × ℝ → ℝ} {a : ℝ} {l : ℝ → ℝ}
    (hw : W ∈ C.T) {u : Point C.m → ℝ} (hu : MapsTo u W (Icc 0 1))
    (ha : a ∈ Icc 0 1) (ht : Tendsto u (along C) (𝓝 a))
    (hl : ContinuousOn l (Icc 0 1))
    (hp : ContinuousOn (Function.uncurry (primitive g)) (C.V ×ˢ Icc 0 1))
    (hc : Uniform C.T C.V (primitive g) l) :
    Tendsto (fun y ↦ primitive g y (u y)) (along C) (𝓝 (l a)) := by
  have hd : Tendsto (l ∘ u) (along C) (𝓝 (l a)) :=
    (hl a ha).tendsto.comp (tendsto_inf.mpr ⟨ht,tendsto_principal.mpr ⟨_,hw,hu⟩⟩)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨A,hA,_,h⟩ := StrictBarrier.evaluation C hl hp hc (half_pos he)
  have h₁ : ∀ᶠ y in along C, y ∈ A := ⟨_,hA,Subset.rfl⟩
  have h₂ : ∀ᶠ y in along C, y ∈ W := ⟨_,hw,Subset.rfl⟩
  filter_upwards [h₁,h₂,Metric.tendsto_nhds.mp hd _ (half_pos he)] with y hy hy' h'
  refine (dist_triangle _ (l (u y)) _).trans_lt ?_
  rw [← add_halves ε]
  exact add_lt_add_of_le_of_lt (by rw [Real.dist_eq]; exact h y hy _ (hu hy')) h'

/-- Theorem 3.32 (nri:tilted:order, eq:work-limit and it:work-section).
All the label limits and the sum of the limiting primitives,
including an empty sum. -/
theorem section_limit (hw : W ∈ C.T) (hs : W ⊆ V)
    {E : Point C.m → ℝ} (hE : C.S.DefScalar W E)
    (hv : ∀ i, MapsTo (v i) (V ×ˢ univ) (Icc 0 1) ∧
      Cap.DefGraph C.S (V ×ˢ univ) (singletonCoord ∘ v i))
    (hd : ∀ i, ContinuousOn (d i) (Icc 0 1) ∧
      ContinuousOn (Function.uncurry (primitive (f i))) (C.V ×ˢ Icc 0 1) ∧
      Uniform C.T C.V (primitive (f i)) (d i)) :
    ∃ η : Fin r → ℝ, (∀ i, η i ∈ Icc 0 1) ∧
      (∀ i, Tendsto (fun y ↦ v i (y,E y)) (along C) (𝓝 (η i))) ∧
      Tendsto (fun y i ↦ v i (y,E y)) (along C) (𝓝 η) ∧
      FamilyLimit (n := 0) C.T W (fun y ↦ work f v (y,E y)) (∑ i, d i (η i)) := by
  choose η hη ht using fun i ↦ section_label C hw hs (hv i).1 (hv i).2 hE
  refine ⟨η,hη,ht,tendsto_pi_nhds.mpr ht,(family_limit_iff C hw).mpr ?_⟩
  exact tendsto_finsetSum Finset.univ (fun i _ ↦
    section_primitive C hw (u := fun y ↦ v i (y,E y))
      (fun y hy ↦ (hv i).1 (show (y,E y) ∈ _ from ⟨hs hy,trivial⟩)) (hη i)
      (ht i) (hd i).1 (hd i).2.1 (hd i).2.2)

#print axioms section_label
#print axioms section_primitive
#print axioms section_limit

end DefinableGradient.Levels.WorkOrder
