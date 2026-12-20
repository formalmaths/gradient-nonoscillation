module

public import DefinableGradient.QuadraticSelectMin
public import DefinableGradient.FiberGerm
public import DefinableGradient.FiberSlice

/-! # The full right germ of the minimum-norm selector -/

@[expose] public section
noncomputable section
open Set WithLp Filter Topology
namespace DefinableGradient.Barrier
open OMinimal Formula Minimum Cover

variable {S : OMinimal} {m k : ℕ} {F : Set (Point (m + 1))}
  {u : Point (m + 1) → Point k}

/-- Lemma 2.55 (nri:s2:quadratic), the magnitude of the selector divided by s
has a definable graph over its positive domain. -/
theorem scaled_norm_def (hk : 0 < k) (hu : S.DefMap F u) (hpos : ∀ z ∈ F, 0 < last m 1 z 0) :
    S.DefScalar F (fun z ↦ (last m 1 z 0)⁻¹ * ‖u z‖) := by
  let n := m + 1
  let a := second n 1 0
  let t := (second m 1 0).lift 1
  apply scalar_of_test
  have h := exists_point (Nat.succ_pos n) hk (P := fun z v ↦
    (fstCoord n 1 z ∈ F ∧ v = u (fstCoord n 1 z)) ∧ 0 ≤ last n 1 z 0 ∧
      (last n 1 z 0 * last m 1 (fstCoord n 1 z) 0) ^ 2 = ‖v‖ ^ 2)
    ((graph hu (Nat.add_pos_right _ hk) (Nat.succ_pos m) ((first n 1).lift k) (second _ k)).conj
      (((Formula.const 0).le (a.lift k) S).conj
        (((a.mul t).lift k).sq.eq (second _ k).sq S)))
  apply iff_test h
  intro z
  dsimp only [n]
  constructor
  · rintro ⟨_,⟨hz,rfl⟩,ha,he⟩
    have ht := hpos _ hz
    have hh := (sq_eq_sq₀ (mul_nonneg ha ht.le) (norm_nonneg _)).mp he
    refine ⟨hz,?_⟩
    rw [← hh]
    field_simp [ht.ne']
  · rintro ⟨hz,ha⟩
    have ht := hpos _ hz
    refine ⟨_,⟨hz,rfl⟩,ha ▸ mul_nonneg (inv_nonneg.mpr ht.le) (norm_nonneg _),?_⟩
    rw [ha]
    field_simp [ht.ne']

/-- Lemma 2.55 (nri:s2:quadratic), nri:s2:selector-limit. Cell
decomposition on the line gives a full interval in the selector domain;
one-sided monotonicity of its definable scaled norm turns arbitrarily
small values arbitrarily near zero into convergence to zero. -/
theorem selector_germ (hk : 0 < k) (hF : S.DefSet F) (hu : S.DefMap F u)
    (hpos : ∀ z ∈ F, 0 < last m 1 z 0) (b : Point m)
    (hwit : ∀ γ > (0 : ℝ), ∃ s ∈ Ioo 0 γ,
      concatenate b (singletonCoord s) ∈ F ∧ ‖u (concatenate b (singletonCoord s))‖ < γ * s) :
    (∃ α > (0 : ℝ), ∀ s ∈ Ioo 0 α, concatenate b (singletonCoord s) ∈ F) ∧
      Tendsto (fun s : ℝ ↦ s⁻¹ * ‖u (concatenate b (singletonCoord s))‖) (𝓝[>] 0) (𝓝 0) := by
  let T := {s ∈ Ioi (0 : ℝ) | concatenate b (singletonCoord s) ∈ F}
  have hcl : (0 : ℝ) ∈ closure T := by
    apply Metric.mem_closure_iff.mpr
    intro γ hγ
    obtain ⟨s,hs,hm,_⟩ := hwit γ hγ
    exact ⟨s,⟨hs.1,hm⟩,by simpa [Real.dist_eq,abs_of_pos hs.1] using hs.2⟩
  obtain ⟨_,α,hα,ha⟩ := Unary.vertical_interval hF b (T := T) rfl hcl
  have hI (s) (hs : s ∈ Ioo 0 α) := (ha hs).2
  obtain ⟨g,hg,he⟩ := Unary.slice_germ (scaled_norm_def hk hu hpos) b hα hI
  have he' : ∀ᶠ s : ℝ in 𝓝[>] 0, g s = s⁻¹ * ‖u (concatenate b (singletonCoord s))‖ := by
    simpa only [last_concat,singletonCoord,WithLp.ofLp_toLp] using he
  refine ⟨⟨α,hα,hI⟩,(Unary.definable_squeeze hg ?_ ?_).congr' he'⟩
  · intro δ hδ
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin,he'] with s hs h
    rw [h]
    exact (neg_lt_zero.mpr hδ).trans_le (mul_nonneg (inv_nonneg.mpr (le_of_lt hs)) (norm_nonneg _))
  · intro δ hδ hn
    obtain ⟨r,hr,hne⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hn.and he')
    obtain ⟨s,hs,_,hh⟩ := hwit (min δ r) (lt_min hδ hr)
    obtain ⟨h₁,h₂⟩ := hne (show s ∈ Ioo 0 r from ⟨hs.1,hs.2.trans_le (min_le_right _ _)⟩)
    apply h₁
    rw [h₂,← div_eq_inv_mul]
    exact (div_lt_iff₀ hs.1).mpr
      (hh.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.1.le))

#print axioms scaled_norm_def
#print axioms selector_germ

end DefinableGradient.Barrier
