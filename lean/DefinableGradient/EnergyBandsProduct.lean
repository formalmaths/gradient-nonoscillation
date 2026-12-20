module

public import DefinableGradient.EnergyBandsGraph

/-! # Chain rule for the product of base and energy -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.EnergyBands
open Matrix OMinimal Formula Minimum NormalChart BandCells

variable (C : Profile) {V : Set (Point C.m)} {a c : Point C.m → ℝ}
  {l u : Point C.m → Point C.k} {ε : Point C.k} {B : Set (Point C.m × ℝ)}

/-- Lemma 3.25 (lem:bands, eq:band-unit and eq:band-chain). Express
Lemma 3.23 in base and scalar coordinates. Evaluate it on every direction
after the linear identification of the product with Euclidean space. -/
theorem product_chain {e : Point C.m × ℝ → ℝ}
    (ho : IsOpen B) (hd : C.S.DefSet (Cap.pair '' B))
    (he : ContDiffOn ℝ 2 e B) (hg : Cap.DefGraph C.S B (singletonCoord ∘ e))
    (hm : ∀ z ∈ B, (z.1, e z) ∈ C.E) (hf : ContDiffOn ℝ 2 (fun z ↦ C.f (z.1, e z)) B) :
    ∀ z ∈ B, ∀ d : Point C.m × ℝ, fderiv ℝ e z d = ⟪C.qstar (z.1, e z), d.1⟫ +
      C.a z.1 * ⟪C.Astar (z.1, e z), fderiv ℝ (fun w ↦ C.σ (w.1, e w)) z d⟫ := by
  let p : ℕ+ := ⟨C.m.val+1,Nat.succ_pos _⟩
  let T := Cover.patchSplit C.m
  let O := Cap.pair '' B
  let Y := (ContinuousLinearMap.fst ℝ (Point C.m) ℝ).comp T.toContinuousLinearMap
  let b := fun x : Point p ↦ (Y x,e (T x))
  have hO : IsOpen O := (splitHomeo C.m).isOpenMap _ ho
  have ht : MapsTo T O B := by
    rintro _ ⟨z,hz,rfl⟩
    exact (show T (Cap.pair z) = z from T.apply_symm_apply z).symm ▸ hz
  have hb : MapsTo b O C.E := fun x hx ↦ hm _ (ht hx)
  have hY : MapsTo Y O C.U := by
    intro x hx
    have h := hb hx
    rw [C.levels] at h
    exact h.1
  have hYd : C.S.DefMap O Y := by
    have hN := Nat.add_pos_left p.pos C.m.val
    have hu : Tuple (fun i ↦ Y (fstCoord p C.m i)) :=
      fun j ↦ first p.val C.m.val (j.castAdd 1)
    apply map_of_test
    exact ((first p.val C.m.val).mem hN p.pos hd).conj ((second _ _).eq hu C.S)
  have hed : C.S.DefScalar O (e ∘ T) := by
    change C.S.DefMap O (singletonCoord ∘ (e ∘ Choice.readPair))
    unfold DefMap O
    rw [image_image]
    simp only [Function.comp_apply,Choice.read_pair]
    exact hg
  have hσ : ContDiffOn ℝ 2 (fun z ↦ C.σ (z.1, e z)) B :=
    hf.fst.congr fun z hz ↦ (congrArg Prod.fst (C.selected _ (hm _ hz))).symm
  have h := level_chain_original C p O hO hd Y (e ∘ T) Y.contDiff.contDiffOn hY hYd
    ((he.comp T.contDiff.contDiffOn ht).of_le (by norm_num)) hed b hb (fun _ _ ↦ rfl)
    ((hf.comp T.contDiff.contDiffOn ht).of_le (by norm_num))
  intro z hz d
  have eh := h (T.symm z) (mem_image_of_mem Cap.pair hz) (T.symm d)
  let σ := fun z : Point C.m × ℝ ↦ C.σ (z.1, e z)
  change fderiv ℝ (e ∘ T) (T.symm z) (T.symm d) = _ +
    C.a (Y (T.symm z)) * ⟪C.Astar (b (T.symm z)), fderiv ℝ (σ ∘ T) (T.symm z) (T.symm d)⟫ at eh
  have hT : T (T.symm z) ∈ B := by rwa [T.apply_symm_apply]
  rw [fderiv_comp _ ((he.contDiffAt (ho.mem_nhds hT)).differentiableAt (by norm_num))
    T.differentiableAt,fderiv_comp _ ((hσ.contDiffAt (ho.mem_nhds hT)).differentiableAt
      (by norm_num)) T.differentiableAt] at eh
  erw [Y.fderiv,T.hasFDerivAt.fderiv] at eh
  have hy (w) : Y (T.symm w) = w.1 := by
    change (T (T.symm w)).1 = w.1
    rw [T.apply_symm_apply]
  erw [hy d] at eh
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    b,hy,T.apply_symm_apply] using! eh

#print axioms product_chain

end DefinableGradient.Levels.EnergyBands
