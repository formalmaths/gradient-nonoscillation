module

public import DefinableGradient.WorkOrderRate
public import Mathlib.Topology.Order.Separable
public import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! # Stationarity at nonisolated exceptional levels -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Reserve) {V W : Set (Point C.m)} {r : ℕ} {M : ℝ}
    {e f v : Fin r → Point C.m × ℝ → ℝ} {d : Fin r → ℝ → ℝ}
variable {s t x : ℝ} {γ : ℝ → Point C.m × Point C.k}

/-- Theorem 3.32 (nri:tilted:order, eq:work-graph).
The derivative vanishes almost everywhere on the exceptional
times. Only isolated zeros can be exceptions. -/
theorem graph_zeros (F : ℝ → ℝ) (s t : ℝ) :
    ∀ᵐ x : ℝ, x ∈ Ioo s t → F x = 0 → deriv F x = 0 := by
  let T := {x ∈ Ioo s t | F x = 0}
  apply ae_iff.mpr
  refine measure_mono_null ?_ ((countable_ofPred_isolated_within (s := T)).measure_zero volume)
  intro x hx
  simp only [mem_ofPred_eq,not_forall] at hx
  obtain ⟨h,hf,hd⟩ := hx
  refine ⟨⟨h,hf⟩,?_⟩
  by_contra hne
  have : NeBot (𝓝[T \ {x}] x) := ⟨hne⟩
  have h' : ∃ᶠ z in 𝓝[T \ {x}] x, True := (Eventually.of_forall fun _ ↦ trivial).frequently
  apply hd
  apply deriv_zero_of_frequently_const (c := 0)
  apply frequently_nhdsWithin_iff.mpr
  exact (frequently_nhdsWithin_iff.mp h').mono (fun z hz ↦ ⟨hz.2.1.2,hz.2.2⟩)

/-- Theorem 3.32 (nri:tilted:order, eq:work-graph).
Use the graph gradient formula, split the full derivative, and
apply the tangent projection identity to the vertical component. -/
theorem graph_identity {z : Point C.m × Point C.k} {g : Point C.m → ℝ}
    {τ : Point C.m → Point C.k} (hz : z ∈ C.visits C.V)
    (hσ : gradient g z.1 = C.qstar (z.1, C.H z) +
      C.a z.1 • toEuclideanLin (jacobian τ z.1)ᵀ (C.Astar (z.1, C.H z)))
    (he : fderiv ℝ C.H z (C.Y z, C.Z z) - fderiv ℝ g z.1 (C.Y z) = 0) :
    C.Q z = -C.a z.1 * ⟪C.Astar (z.1, C.H z), fderiv ℝ τ z.1 (C.Y z)⟫ := by
  obtain ⟨hd,_,hu,_⟩ := WorkSquare.actual C hz rfl
  obtain ⟨_,hb,_,hq⟩ := C.square _ hz _ rfl
  have ha := C.width.2.1 _ hu
  have ht := C.tangent z hd
  obtain ⟨hx,hA⟩ := C.derivatives _ hd
  rw [C.restricted] at hd
  have hH : DifferentiableAt ℝ C.H (z.1,z.2) :=
    (C.energy.1.contDiffAt (C.domain.2.1.mem_nhds hd.1)).differentiableAt one_ne_zero
  have hp : (C.proj z.2)ᵀ = C.proj z.2 := by
    rcases C.projection with h | h
    · rw [h _ hd.2.2,transpose_one]
    · rw [(h _ hd.2.2).2,transpose_sub,transpose_one]
      congr 1
      ext i j
      exact mul_comm _ _
  have hZ : fderiv ℝ (fun u ↦ C.H (z.1,u)) z.2 (C.Z z) =
      C.a z.1 * ⟪C.A z,C.Z z⟫ := by
    rw [← inner_gradient_left,hA,← real_inner_smul_left,smul_inv_smul₀ ha.ne',
      ← DiskMetric.pair_transpose,hp,ht]
  have hJ : toEuclideanLin (jacobian τ z.1) (C.Y z) =
      fderiv ℝ τ z.1 (C.Y z) := by
    simp only [jacobian,LinearEquiv.apply_symm_apply,ContinuousLinearMap.coe_coe]
  let A := C.Astar (z.1,C.H z)
  have hh : fderiv ℝ g z.1 (C.Y z) =
      ⟪C.qstar (z.1,C.H z),C.Y z⟫ +
        C.a z.1 * ⟪A,fderiv ℝ τ z.1 (C.Y z)⟫ := by
    rw [← inner_gradient_left,hσ,inner_add_left,real_inner_smul_left,
      real_inner_comm (C.Y z) (toEuclideanLin _ _),
      DiskMetric.pair_transpose,hJ,real_inner_comm _ A]
  rw [DiskMetric.direction hH,hZ,hh,← inner_gradient_left,← hx] at he
  rw [hq,hb,inner_sub_left]
  unfold A at he
  linarith only [he]

/-- Theorem 3.32 (nri:tilted:order, eq:work-graph).
Combine the chain rule and the almost-everywhere stationary
identity on one exceptional graph. -/
theorem graph_rate (hw : W ∈ C.T) (hs : W ⊆ C.V)
    (hγ : ProfileTrajectory C.DK C.Y C.Z W s t γ) {g : Point C.m → ℝ} {τ : Point C.m → Point C.k}
    (hg : ContDiffOn ℝ 2 g C.V)
    (ht : ∀ y ∈ C.V, ∀ E, E = g y → gradient g y = C.qstar (y, E) +
      C.a y • toEuclideanLin (jacobian τ y)ᵀ (C.Astar (y, E))) :
    ∀ᵐ x : ℝ, x ∈ Ioo s t → C.H (γ x) = g (γ x).1 →
      C.Q (γ x) = -C.a (γ x).1 * ⟪C.Astar ((γ x).1, C.H (γ x)),
        fderiv ℝ τ (γ x).1 (C.Y (γ x))⟫ := by
  obtain ⟨_,hd⟩ := difference C C.mem.2 hs hγ hg
  filter_upwards [graph_zeros (fun x ↦ C.H (γ x) - g (γ x).1) s t] with x h hx he
  have hz := visit_mono C C.mem.1 hs (path_visits C hw hγ (Ioo_subset_Icc_self hx))
  exact graph_identity C hz (ht _ (hs (hγ.2.2.1 (Ioo_subset_Icc_self hx)).1) _ he)
    ((hd x hx).deriv.symm.trans (h hx (sub_eq_zero.mpr he)))

#print axioms graph_zeros
#print axioms graph_identity
#print axioms graph_rate

end DefinableGradient.Levels.WorkOrder
