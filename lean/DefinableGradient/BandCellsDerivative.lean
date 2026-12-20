module

public import DefinableGradient.BandCellsSignDef

/-! # The sign of the energy derivative on a compatible cylinder -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart

variable {S : OMinimal} {p m k n : ℕ+} {L : Set (Point p × Point m × ℝ)}
  {f : Point p × Point m × ℝ → Point n} {b : Point p × Point m × ℝ → Point k}

/-- Lemma 3.24 (lem:band-cells, eq:parameter-derivative), the sign
on a cylinder is twice the indicator of empty difference minus one. -/
def epsilon (B : Set (Point p × Point m × ℝ)) (L : Set (Point p × Point m × ℝ))
    (b : Point p × Point m × ℝ → Point k) : Point k := by
  classical
  exact WithLp.toLp 2 fun ν ↦ 2 * (if B \ P L b ν = ∅ then 1 else 0) - 1

/-- Lemma 3.24 (lem:band-cells, eq:parameter-derivative), the
coefficient belongs to the specified two-point set. -/
theorem epsilon_sign (B : Set (Point p × Point m × ℝ)) (ν : Fin k) :
    IsSign (epsilon B L b ν) := by
  simp only [epsilon,WithLp.ofLp_toLp,IsSign]
  split <;> norm_num

/-- Lemma 3.24 (lem:band-cells, eq:parameter-derivative), a nonnegative
right slope on an interval forces a nonnegative derivative. Conversely a
strictly positive derivative forces membership in the right comparison set. -/
theorem derivative_sign {t : Point p} {y : Point m} {E : ℝ} (ν : Fin k)
    (ho : ∀ᶠ x in 𝓝 E, (t, y, x) ∈ L)
    (hd : DifferentiableAt ℝ (fun x ↦ b (t, y, x) ν) E) :
    ((t, y, E) ∈ P L b ν → 0 ≤ deriv (fun x ↦ b (t, y, x) ν) E) ∧
    ((t, y, E) ∉ P L b ν → deriv (fun x ↦ b (t, y, x) ν) E ≤ 0) := by
  have ht := hd.hasDerivAt.tendsto_slope.mono_left (nhdsGT_le_nhdsNE E)
  constructor
  · rintro ⟨_,δ,hδ,hL,h⟩
    apply ge_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right E hδ)] with x hx
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (h x ⟨hx,hL hx⟩)) (sub_nonneg.mpr hx.1.le)
  · intro hn
    by_contra! h
    have hpos := ht.eventually (lt_mem_nhds h)
    obtain ⟨a,ha,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (hpos.and (ho.filter_mono nhdsWithin_le_nhds))
    apply hn
    refine ⟨ho.self_of_nhds,a-E,sub_pos.mpr ha,?_⟩
    rw [add_sub_cancel]
    refine ⟨fun x hx ↦ (hs hx).2,fun x hx ↦ ?_⟩
    have hv := (hs hx.1).1
    rw [slope_def_field] at hv
    have hx' := (lt_div_iff₀ (sub_pos.mpr hx.1.1)).mp hv
    rw [zero_mul] at hx'
    exact (sub_pos.mp hx').le

/-- Lemma 3.24 (lem:band-cells, eq:parameter-derivative), either
compatibility case gives the absolute value, including zero derivative. -/
theorem signed {B : Set (Point p × Point m × ℝ)} {t : Point p} {y : Point m} {E : ℝ}
    (ν : Fin k) (hz : (t, y, E) ∈ B) (h : B ⊆ P L b ν ∨ Disjoint B (P L b ν))
    (ho : ∀ᶠ x in 𝓝 E, (t, y, x) ∈ L)
    (hd : DifferentiableAt ℝ (fun x ↦ b (t, y, x) ν) E) :
    epsilon B L b ν * deriv (fun x ↦ b (t, y, x) ν) E = |deriv (fun x ↦ b (t, y, x) ν) E| := by
  obtain ⟨hp,hn⟩ := derivative_sign ν ho hd
  simp only [epsilon,WithLp.ofLp_toLp]
  split
  next he =>
    rw [abs_of_nonneg (hp (Set.sdiff_eq_empty.mp he hz))]
    ring
  next he =>
    have hh := h.resolve_left fun hs ↦ he (Set.sdiff_eq_empty.mpr hs)
    rw [abs_of_nonpos (hn (Set.disjoint_left.mp hh hz))]
    ring

#print axioms epsilon
#print axioms epsilon_sign
#print axioms derivative_sign
#print axioms signed

end DefinableGradient.Levels.BandCells
