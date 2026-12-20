module

public import DefinableGradient.EnergyBandsUnit
public import DefinableGradient.ClusterPrimitive

/-! # Positive speed and the signed length of an energy interval -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.EnergyBands
open Matrix OMinimal Formula Minimum NormalChart BandCells

variable (C : Profile) {V : Set (Point C.m)} {a c : Point C.m → ℝ}
  {l u : Point C.m → Point C.k} {ε : Point C.k} {B : Set (Point C.m × ℝ)}

/-- Lemma 3.25 (lem:bands, eq:band-increasing). The signed distance
from the lower endpoint in the chosen coordinate directions. -/
def height (ε : Point C.k) (l : Point C.m → Point C.k) (z : Point C.m × ℝ) :=
  ⟪ε, C.σ z - l z.1⟫

/-- Lemma 3.25 (lem:bands, eq:band-coordinate). The signed endpoint
increment ℓ on the base. -/
def span (ε : Point C.k) (l u : Point C.m → Point C.k) (y : Point C.m) :=
  ⟪ε, u y - l y⟫

/-- Lemma 3.25 (lem:bands, eq:band-increasing). The unit identity
forces positive speed. The cylinder signs express the derivative of g
as the sum of the coordinate speeds. -/
theorem increasing (l : Point C.m → Point C.k)
    (hs : B ⊆ C.E) (ho : IsOpen B) (hd : C.S.DefSet (Cap.pair '' B))
    (hf : ContDiffOn ℝ 2 C.f B) {y : Point C.m} {E : ℝ} (h : (y, E) ∈ B)
    (he : ⟪ε, deriv (fun t ↦ C.σ (y, t)) E⟫ = ∑ j, |deriv (fun t ↦ C.σ (y, t) j) E|) :
    let w := fun t ↦ C.σ (y, t)
    let g := fun t ↦ height C ε l (y, t)
    (0 < ‖deriv w E‖ ∧ ‖deriv w E‖ ≤ ∑ j, |deriv (fun t ↦ w t j) E|) ∧
    (∑ j, |deriv (fun t ↦ w t j) E|) = deriv g E := by
  have hp : ContDiffOn ℝ 2 C.σ B :=
    hf.fst.congr fun _ hz ↦ (congrArg Prod.fst (C.selected _ (hs hz))).symm
  have hw : DifferentiableAt ℝ (fun t ↦ C.σ (y,t)) E :=
    ((hp.contDiffAt (ho.mem_nhds h)).differentiableAt (by norm_num)).comp E
      (differentiableAt_const _ |>.prodMk differentiableAt_id)
  have hu := band_unit C hs ho hd hf h
  refine ⟨⟨norm_pos_iff.mpr ?_,?_⟩,?_⟩
  · intro hz
    simp only [hz,inner_zero_right,mul_zero] at hu
    exact one_ne_zero hu
  · simpa only [Unary.deriv_coords _ hw] using
      (Cluster.norm_le_abs_sum (deriv (fun t ↦ C.σ (y,t)) E))
  · exact he.symm.trans ((innerSL ℝ ε).hasFDerivAt.comp_hasDerivAt E
      (hw.hasDerivAt.sub_const (l y))).deriv.symm

/-- Lemma 3.25 (lem:bands). Bound each signed coordinate difference
by the diameter of K. -/
theorem span_bound (he : ∀ i, IsSign (ε i)) {y : Point C.m} (hl : l y ∈ C.K) (hu : u y ∈ C.K) :
    span C ε l u y ≤ C.k.val * Metric.diam C.K := by
  have hh := Metric.dist_le_diam_of_mem C.compact.2.1.isBounded hu hl
  rw [dist_eq_norm] at hh
  rw [span,PiLp.inner_apply]
  calc
    _ ≤ ∑ _ : Fin C.k, Metric.diam C.K := by
      apply Finset.sum_le_sum
      intro i _
      have hi := (PiLp.norm_apply_le (u y - l y) i).trans hh
      rw [Real.norm_eq_abs] at hi
      rw [Real.inner_apply]
      apply (le_abs_self _).trans
      have hε : |ε i| = 1 := by rcases he i with h|h <;> rw [h] <;> norm_num
      rw [abs_mul,hε]
      simpa only [one_mul,mul_one] using hi
    _ = _ := by simp

#print axioms height
#print axioms span
#print axioms increasing
#print axioms span_bound

end DefinableGradient.Levels.EnergyBands
