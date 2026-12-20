module

public import DefinableGradient.PolarTestMean

/-! # The small polar gradient -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.PolarTests
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits FrameWeighted

variable (C : Data) {A Y : Set (Point (C.m + 1))} {j : Point (C.m + 1) → ℝ}
    {e : Point (C.m + 1)} {ε σ t : ℝ}

/-- Lemma 4.4 (lem:polar-type, nri:glorder:polargrad). Intersect the
two-sided tests for all m+1 coordinates and use the bound by m+1
times the largest coordinate of the weighted gradient. -/
theorem gradient_small (ha : A ∈ C.polarFamily) (ho : IsOpen A)
    (hb : Bornology.IsBounded (j '' A)) (hd : C.S.DefScalar A j)
    (hc : ContDiffOn ℝ 1 j A) :
    FamilyLittleO (m := ⟨C.m + 1,Nat.succ_pos _⟩) (n := 0) C.polarFamily A
      (fun q ↦ q (Fin.last C.m) • fderiv ℝ j q) (fun _ ↦ 1) := by
  intro ε hε
  let d : ℝ := (↑(C.m + 1 : ℕ))
  have hd₁ : 1 ≤ d := by unfold d; norm_cast; omega
  have hd₀ := zero_lt_one.trans_le hd₁
  have hs : Real.sqrt d ≤ d := Real.sqrt_le_iff.mpr
    ⟨hd₀.le,by nlinarith⟩
  let e := EuclideanSpace.basisFun (Fin (C.m + 1)) ℝ
  have hall (F : Finset (Fin (C.m + 1))) :
      ∃ V ∈ C.polarFamily, ∀ z ∈ V, z ∈ A → ∀ i ∈ F,
        |z (Fin.last C.m) * D j (e i) z| ≤ ε / d := by
    induction F using Finset.induction_on with
    | empty => exact ⟨_,ha,by simp⟩
    | @insert i F _ ih =>
      obtain ⟨V,hv,h⟩ := ih
      obtain ⟨W,hw,h'⟩ := small_entry C ha ho hb hd hc (e.norm_eq_one i) (div_pos hε hd₀)
      refine ⟨_,(complete C).inter_mem hv hw,?_⟩
      rintro z ⟨hz,hz'⟩ hx k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact h' z hz' hx
      exact h z hz hx k hk
  obtain ⟨V,hv,h⟩ := hall Finset.univ
  refine ⟨V,hv,?_⟩
  intro z hz hvz
  change Point (C.m + 1) at z
  change ‖z (Fin.last C.m) • (fderiv ℝ j z : Point (C.m + 1) →L[ℝ] ℝ)‖ ≤ ε * 1
  rw [mul_one,← toDual_gradient,← map_smul,LinearIsometryEquiv.norm_map]
  refine (column_bound _ (div_pos hε hd₀).le ?_).trans
    ((mul_le_mul_of_nonneg_right hs (div_pos hε hd₀).le).trans_eq (mul_div_cancel₀ ε hd₀.ne'))
  intro i
  erw [← EuclideanSpace.inner_basisFun_real,real_inner_smul_left,inner_gradient_left]
  exact h z hvz hz i (Finset.mem_univ _)

#print axioms gradient_small

end DefinableGradient.Excursions.PolarTests
