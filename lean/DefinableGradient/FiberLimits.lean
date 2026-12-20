module

public import DefinableGradient.FiberTangential
public import DefinableGradient.FrameWeighted
public import DefinableGradient.UnaryCoords

/-! # Coordinate segments and finite coordinate estimates -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Unary

/-- Lemma 2.53 (nri:s2:diff). The open exceptional cell is empty by
applying the segment contradiction inside a ball about any of its points. -/
theorem exceptional_cell_empty {m : ℕ} {A : Set (Point m)} (ho : IsOpen A)
    {γ ε : Point m → ℝ} (hcγ : ContinuousOn γ A) (hcε : ContinuousOn ε A)
    (hp : ∀ x ∈ A, 0 < γ x ∧ 0 < ε x) {σ : ℝ} (e : Point m) (he : ‖e‖ = 1)
    (g : Point m → ℝ → ℝ)
    (hd : ∀ x ∈ A, ∀ s ∈ Ioo 0 (γ x),
      DifferentiableAt ℝ (fun y ↦ g y s) x ∧ ε x ≤ σ * fderiv ℝ (fun y ↦ g y s) x e)
    (hl : ∀ x ∈ A, Tendsto (g x) (𝓝[>] 0) (𝓝 0)) : A = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp ho x hx
  have hh := half_pos hr
  let path (t : ℝ) := x + t • e
  have hpath : Continuous path := continuous_const.add (continuous_id.smul continuous_const)
  have hmem : MapsTo path (Icc 0 (r/2)) A := by
    intro t ht
    apply hball
    simpa [path,Metric.mem_ball,dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,he]
      using ht.2.trans_lt (half_lt_self hr)
  exact no_exceptional_segment hh (hcγ.comp hpath.continuousOn hmem)
    (hcε.comp hpath.continuousOn hmem) (fun t ht ↦ hp _ (hmem ht))
    (fun t ht ↦ hd _ (hmem ht)) (hl x hx) (hl _ (hmem (right_mem_Icc.mpr hh.le)))

/-- Lemma 2.53 (nri:s2:diff), nri:s2:diff-estimate. Passage from
finitely many entries to the Euclidean operator norm, also when the
base has dimension zero. -/
theorem operator_limit {m k : ℕ} (L : ℝ → Point m →L[ℝ] Point k)
    (hl : ∀ j : Fin m, ∀ i : Fin k, Tendsto
      (fun s ↦ L s (EuclideanSpace.basisFun (Fin m) ℝ j) i) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s ↦ ‖L s‖) (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C := Real.sqrt m * Real.sqrt k
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  let δ := ε / (C + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hentries : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ j : Fin m, ∀ i : Fin k,
      |L s (EuclideanSpace.basisFun (Fin m) ℝ j) i| < δ := by
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro i
    simpa only [Real.dist_eq,sub_zero] using (Metric.tendsto_nhds.mp (hl j i) δ hδ)
  filter_upwards [hentries] with s hs
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  have hb := NormalChart.FrameWeighted.op_bound (L s) hδ.le (fun j i ↦ (hs j i).le)
  rw [← mul_assoc] at hb
  have he : (C+1) * δ = ε := by
    unfold δ
    field_simp [show C + 1 ≠ 0 by linarith]
  exact hb.trans_lt (show C * δ < ε by linarith)

/-- Lemma 2.53 (nri:s2:diff), combine base-entry limits with the
coordinatewise radial estimates s |∂ₛ fᵢ| → 0 at fixed base. -/
theorem finite_derivative_limit {m : ℕ} {k : ℕ+} (L : ℝ → Point m →L[ℝ] Point k)
    (v : ℝ → Point k) (hl : ∀ j : Fin m, ∀ i : Fin k, Tendsto
      (fun s ↦ L s (EuclideanSpace.basisFun (Fin m) ℝ j) i) (𝓝[>] 0) (𝓝 0))
    (hv : ∀ i : Fin k, Tendsto (fun s : ℝ ↦ s * |v s i|) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s : ℝ ↦ ‖L s‖ + s * ‖v s‖) (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto (fun s : ℝ ↦ s • v s) (𝓝[>] 0) (𝓝 (0 : Point k)) := by
    apply tendsto_coords
    intro i
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine (hv i).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    change s * |v s i| = ‖s * v s i‖
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < s from hs)]
  have hrad : Tendsto (fun s : ℝ ↦ s * ‖v s‖) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_zero_iff_norm_tendsto_zero.mp hs).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s ht
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < s from ht)]
  simpa only [add_zero] using (operator_limit L hl).add hrad

#print axioms exceptional_cell_empty
#print axioms operator_limit
#print axioms finite_derivative_limit
end DefinableGradient.Unary
