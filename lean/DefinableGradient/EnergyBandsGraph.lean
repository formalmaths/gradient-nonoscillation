module

public import DefinableGradient.EnergyBandsCover

/-! # Exceptional graphs and their chain rule -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.EnergyBands
open Matrix OMinimal Formula Minimum NormalChart BandCells

variable (C : Profile) {V : Set (Point C.m)} {a c : Point C.m → ℝ}
  {l u : Point C.m → Point C.k} {ε : Point C.k} {B : Set (Point C.m × ℝ)}

/-- Lemma 3.25 (lem:bands, eq:graph-chain, eq:band-chain).
Transpose the position differential in the horizontal chain rule. -/
theorem horizontal {y : Point C.m} {E : ℝ} {g : Point C.m → ℝ}
    {τ : Point C.m → Point C.k}
    (he : ∀ d, fderiv ℝ g y d = ⟪C.qstar (y, E), d⟫ +
      C.a y * ⟪C.Astar (y, E), fderiv ℝ τ y d⟫) :
    gradient g y = C.qstar (y, E) +
      C.a y • toEuclideanLin (jacobian τ y)ᵀ (C.Astar (y, E)) := by
  apply ext_inner_left ℝ
  intro d
  rw [real_inner_comm _ d,inner_gradient_left,he,inner_add_right,
    real_inner_smul_right,DiskMetric.pair_transpose,jacobian,LinearEquiv.apply_symm_apply,
    ContinuousLinearMap.coe_coe,real_inner_comm d,real_inner_comm (fderiv ℝ τ y d)]

/-- Lemma 3.25 (lem:bands, it:band-graphs, eq:graph-chain). Define τ
by evaluation of the selected position along λ. The first component
of the selected triple gives C² regularity. Apply Lemma 3.23 on V. -/
theorem exceptional {g : Point C.m → ℝ} (hs : V ⊆ C.U) (ho : IsOpen V) (hv : C.S.DefSet V)
    (hg : ContDiffOn ℝ 2 g V) (hd : C.S.DefScalar V g)
    (hE : ∀ y ∈ V, (y, g y) ∈ C.E) (hc : ContDiffOn ℝ 2 (fun y ↦ C.f (y, g y)) V) :
    ∃ τ : Point C.m → Point C.k, ContDiffOn ℝ 2 τ V ∧ MapsTo τ V C.K ∧ C.S.DefMap V τ ∧
      ∀ y ∈ V, ∀ E, E = g y → τ y = C.σ (y, E) ∧
        gradient g y = C.qstar (y, E) +
          C.a y • toEuclideanLin (jacobian τ y)ᵀ (C.Astar (y, E)) := by
  let b := fun y ↦ (y, g y)
  have hm : MapsTo b V C.E := fun y hy ↦ hE y hy
  have hid : C.S.DefMap V id := by
    apply map_of_test
    exact ((first _ _).mem (Nat.add_pos_left C.m.pos _) C.m.pos hv).conj
      ((second _ _).eq (first _ _) C.S)
  have hp := ChainRule.parameter_def C (p := C.m) (b := b) hid hd (fun _ _ ↦ rfl)
  refine ⟨C.σ ∘ b,hc.fst.congr (fun y hy ↦ (congrArg Prod.fst (C.selected _ (hE y hy))).symm),
    C.definitions.2.2.2.1.comp hm,ChainRule.selected_def C (p := C.m) C.definitions.1 hp hm,?_⟩
  rintro y hy _ rfl
  refine ⟨rfl,horizontal C ?_⟩
  intro d
  have h := level_chain_original C C.m V ho hv id g contDiffOn_id (fun _ hy ↦ hs hy)
    hid (hg.of_le (by norm_num)) hd b hm (fun _ _ ↦ rfl) (hc.of_le (by norm_num)) y hy d
  rw [fderiv_id] at h
  exact h

#print axioms horizontal
#print axioms exceptional

end DefinableGradient.Levels.EnergyBands
