module

public import DefinableGradient.ReturnDiskChainFibers

/-! # The level chain rule on each smooth label domain -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.DiskWork
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

variable (C : Comparison) {V : Set (Point C.m)} {e : Point C.m × ℝ → ℝ}
  {σ : Point C.m × ℝ → Point C.k} {D : Set (Point C.m × ℝ)}
local notation "T₀" => Ioo (0 : ℝ) 1

/-- Lemma 6.5 (lem:return-work, eq:return-chain). Apply Lemma 3.23
to the base projection and the label on the open smooth locus. As in
the product computation for Lemma 3.25, identify the Euclidean
directions with pairs, here using only C¹ regularity of the triple. -/
theorem label_derivative (ho : IsOpen D) (hd : DefProduct C.S D)
    (he : ContDiffOn ℝ 1 e D) (hg : Cap.DefGraph C.S D (singletonCoord ∘ e))
    (hm : ∀ z ∈ D, (z.1, e z) ∈ C.E)
    (hf : ContDiffOn ℝ 1 (fun z ↦ C.f (z.1, e z)) D)
    (hσ : ∀ z ∈ D, σ z = C.σ (z.1, e z)) :
    ∀ z ∈ D, ∀ d : Point C.m × ℝ, fderiv ℝ e z d = ⟪C.qstar (z.1, e z), d.1⟫ +
      C.a z.1 * ⟪C.Astar (z.1, e z), fderiv ℝ σ z d⟫ := by
  let p : ℕ+ := ⟨C.m.val+1,Nat.succ_pos _⟩
  let T := Cover.patchSplit C.m
  let O := Cap.pair '' D
  let Y := (ContinuousLinearMap.fst ℝ (Point C.m) ℝ).comp T.toContinuousLinearMap
  let b := fun x : Point p ↦ (Y x,e (T x))
  have hO : IsOpen O := (splitHomeo C.m).isOpenMap _ ho
  have ht : MapsTo T O D := by
    rintro _ ⟨z,hz,rfl⟩
    exact (show T (Cap.pair z) = z from T.apply_symm_apply z).symm ▸ hz
  have hb : MapsTo b O C.E := fun x hx ↦ hm _ (ht hx)
  have hY : MapsTo Y O C.U := by
    intro x hx
    have h := hb hx
    rw [C.levels] at h
    exact h.1
  have hYd : C.S.DefMap O Y := base_projection C.toProfile hd
  have hed : C.S.DefScalar O (e ∘ T) := graph_iff.mp hg
  have h := level_chain_original C.toProfile p O hO hd Y (e ∘ T) Y.contDiff.contDiffOn
    hY hYd (he.comp T.contDiff.contDiffOn ht) hed b hb (fun _ _ ↦ rfl)
    (hf.comp T.contDiff.contDiffOn ht)
  let η := fun w : Point C.m × ℝ ↦ C.σ (w.1,e w)
  have hη : ContDiffOn ℝ 1 η D :=
    hf.fst.congr fun z hz ↦ (congrArg Prod.fst (C.selected _ (hm _ hz))).symm
  intro z hz d
  have hEq : σ =ᶠ[𝓝 z] η := by
    filter_upwards [ho.mem_nhds hz] with w hw using hσ w hw
  rw [hEq.fderiv_eq]
  have eh := h (T.symm z) (mem_image_of_mem Cap.pair hz) (T.symm d)
  change fderiv ℝ (e ∘ T) (T.symm z) (T.symm d) = _ +
    C.a (Y (T.symm z)) * ⟪C.Astar (b (T.symm z)), fderiv ℝ (η ∘ T) (T.symm z) (T.symm d)⟫ at eh
  have hT : T (T.symm z) ∈ D := by rwa [T.apply_symm_apply]
  rw [fderiv_comp _ ((he.contDiffAt (ho.mem_nhds hT)).differentiableAt one_ne_zero)
    T.differentiableAt,fderiv_comp _ ((hη.contDiffAt (ho.mem_nhds hT)).differentiableAt
      one_ne_zero) T.differentiableAt] at eh
  erw [Y.fderiv,T.hasFDerivAt.fderiv] at eh
  have hy (w) : Y (T.symm w) = w.1 := by
    change (T (T.symm w)).1 = w.1
    rw [T.apply_symm_apply]
  erw [hy d] at eh
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    b,hy,T.apply_symm_apply] using! eh

#print axioms label_derivative

end DefinableGradient.Return.DiskWork
