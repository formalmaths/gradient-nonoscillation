module

public import DefinableGradient.WorkOrderRatio

/-! # The denominator along the selected profile -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Reserve) {e : Point C.m × ℝ → ℝ} {σ : Point C.m × ℝ → Point C.k}
  {M : ℝ} {y : Point C.m} {v : ℝ}

open EnergyBands Choice FrameCalc

/-- Theorem 3.32 (nri:tilted:order, eq:work-kernel).
Definability of Dj G⁻¹ q* and A* pulled back to the whole band. -/
theorem pulled_maps
    (hd : Cap.DefGraph C.S (C.V ×ˢ Ioo 0 1) (singletonCoord ∘ e))
    (hl : ∀ z ∈ C.V ×ˢ Ioo (0 : ℝ) 1, (z.1, e z) ∈ C.levelsV) :
    let Q := Cap.pair '' (C.V ×ˢ Ioo (0 : ℝ) 1)
    let y := fstCoord C.m 1
    let b := fun z ↦ (y z, e (readPair z))
    C.S.DefScalar Q (C.a ∘ y) ∧ C.S.DefMap Q (C.Astar ∘ b) ∧
    C.S.DefMap Q (fun z ↦ fderiv ℝ C.j (y z)
      (toEuclideanLin (C.G (y z))⁻¹ (C.qstar (b z)))) := by
  intro Q y b
  let p : ℕ+ := ⟨C.m.val + 1,Nat.succ_pos _⟩
  have hv := C.family.members _ C.mem.1
  have hy : C.S.DefMap Q y := base_projection C.toProfile (unit_domain C.m.pos hv.2)
  have hV : MapsTo y Q C.V := by
    rintro _ ⟨⟨u,t⟩,hu,rfl⟩
    simpa only [y,Cap.pair,fstCoord_concat] using hu.1
  have hu : MapsTo y Q C.U := hV.mono_right hv.1
  have he : C.S.DefScalar Q (e ∘ readPair) := graph_iff.mp hd
  have hb := ChainRule.parameter_def C.toProfile (p := p) (b := b) hy he (fun _ _ ↦ rfl)
  have hE : MapsTo b Q C.E := by
    rintro _ ⟨z,hz,rfl⟩
    have h := hl z hz
    rw [C.restrictedLevels] at h
    change ((readPair (Cap.pair z)).1,e (readPair (Cap.pair z))) ∈ C.E
    rw [read_pair]
    exact h.1
  have hq := ChainRule.selected_def C.toProfile (p := p) C.definitions.2.1 hb hE
  refine ⟨RankAux.compose_def C.m.pos hy C.width.2.2 hu,
    ChainRule.selected_def C.toProfile (p := p) C.definitions.2.2.1 hb hE,?_⟩
  have hG : MDef C.S C.U C.G := C.metric.2.1
  have hi := hG.inv C.m.pos C.m.pos (fun x hx ↦ (C.metric.2.2.1 _ hx).2.det_pos.ne')
  have hI : MDef C.S Q (fun z ↦ (C.G (y z))⁻¹) := RankAux.compose_def C.m.pos hy hi hu
  have hj : MDef C.S Q (fun z ↦ jacobian C.j (y z)) :=
    RankAux.compose_def C.m.pos hy (RankAux.jacobian_def C.n.pos C.mem.2 C.rows.2.2.1
      (C.rows.1.of_le (by norm_num))) hV
  have hw := action_def (Nat.succ_pos C.m.val) C.n.pos C.m.pos hj
    (action_def (Nat.succ_pos C.m.val) C.m.pos C.m.pos hI hq)
  simp only [jacobian,LinearEquiv.apply_symm_apply,ContinuousLinearMap.coe_coe] at hw
  exact hw

/-- Theorem 3.32 (nri:tilted:order, eq:work-kernel).
The squared denominator is definable on the packed band. -/
theorem square_def
    (hd : Cap.DefGraph C.S (C.V ×ˢ Ioo 0 1) (singletonCoord ∘ e))
    (hl : ∀ z ∈ C.V ×ˢ Ioo (0 : ℝ) 1, (z.1, e z) ∈ C.levelsV) :
    C.S.DefScalar (Cap.pair '' (C.V ×ˢ Ioo (0 : ℝ) 1))
      (fun x ↦ (C.a (readPair x).1 * C.μ ((readPair x).1, e (readPair x))) ^ 2) := by
  obtain ⟨ha,hA,hw⟩ := pulled_maps C hd hl
  have h := denominator_def (Nat.succ_pos _) C.k.pos C.n.pos ha hA hw
  unfold DefScalar DefMap at h ⊢
  refine Eq.mp (congrArg C.S.DefSet (image_congr ?_)) h
  rintro _ ⟨⟨y,t⟩,ht,rfl⟩
  simp only [Function.comp_apply,read_pair]
  rw [mul_pow,mu_eq C (hl _ ht),Real.sq_sqrt (by positivity)]
  simp only [Cap.pair,fstCoord_concat]

#print axioms pulled_maps
#print axioms square_def

end DefinableGradient.Levels.WorkOrder
