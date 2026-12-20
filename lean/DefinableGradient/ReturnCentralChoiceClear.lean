module

public import DefinableGradient.ReturnCentralChoiceMaps
public import DefinableGradient.RowsChain
import Mathlib.Tactic.Linarith

/-! # Lemma 6.4 (nri:central), chain rule and clearance for selected observations -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.Central
open OMinimal Formula Minimum WithLp NormalChart Cover NormalChart.Rows

variable (C : Anchored) {E : Set (Point C.m)}
  {A G : Set (Point C.m × Point 2)}
  {F : Point C.m × Point 2 → Point (C.k.val + 1)} {ν τ : ℝ}

open Filter Topology

/-- Lemma 6.4 (nri:central), the chain-rule upper bound in
eq:central-contradiction. Use the equality defining ϑ on a neighborhood. -/
theorem selection_bound {φ : Point C.m → Point 2} {ϑ : Point C.m → Point (C.k.val + 1)}
    {y : Point C.m} (hf : DifferentiableAt ℝ F (y, φ y)) (hφ : DifferentiableAt ℝ φ y)
    (he : ϑ =ᶠ[𝓝 y] fun x ↦ F (x, φ x))
    (hv : ‖vertical F y (φ y)‖ ≤ 2 + 4 * (C.k.val : ℝ)) :
    ‖horizontal F y (φ y)‖ ≤
      ‖fderiv ℝ ϑ y‖ + (2 + 4 * (C.k.val : ℝ)) * ‖fderiv ℝ φ y‖ := by
  have h : horizontal F y (φ y) =
      fderiv ℝ ϑ y - (vertical F y (φ y)).comp (fderiv ℝ φ y) := by
    rw [he.fderiv_eq]
    apply ContinuousLinearMap.ext
    intro b
    change horizontal F y (φ y) b = fderiv ℝ (fun x ↦ F (x,φ x)) y b -
      vertical F y (φ y) (fderiv ℝ φ y b)
    rw [Rows.chain hφ hf,add_sub_cancel_right]
  rw [h]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl
    (((vertical F y (φ y)).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_right hv (norm_nonneg _))))

#print axioms selection_bound

/-- Lemma 6.4 (nri:central), take the center in the width-scale ball of
Lemma 3.8(iv) for each bounded, definable C¹ observation. -/
theorem clear_center {q : ℕ+} {f : Point C.m → Point q} (he : E ∈ C.family) (ho : IsOpen E)
    (hc : ContDiffOn ℝ 1 f E) (hb : Bornology.IsBounded (f '' E)) (hd : C.S.DefMap E f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ C.family, ∀ y ∈ V, C.a y * ‖fderiv ℝ f y‖ ≤ ε := by
  obtain ⟨V,hV,h⟩ := C.toWidth.observation one_pos hε he ho hc hb hd
  refine ⟨V,hV,?_⟩
  intro y hy
  have ha := C.width.2.1 _ (hV.1 hy)
  have hball : y ∈ Metric.closedBall y (1 * C.a y) :=
    Metric.mem_closedBall_self (by positivity)
  exact le_trans (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (norm_nonneg _)))
    (h y hy y hball).2

#print axioms clear_center

/-- Lemma 6.4 (nri:central), eq:central-clear. Apply the clearance estimate
at the common tolerance for the two selected maps, and at τ for ψ. -/
theorem clear_three {V} (hv : V ∈ C.family) (hopen : IsOpen V) (hs : V ⊆ E)
    {φ : Point C.m → Point 2} {ϑ : Point C.m → Point (C.k.val + 1)}
    (hφ : C.S.DefMap E φ) (hbφ : Bornology.IsBounded (φ '' E)) (hcφ : ContDiffOn ℝ 1 φ V)
    (hϑ : C.S.DefMap E ϑ) (hbϑ : Bornology.IsBounded (ϑ '' E)) (hcϑ : ContDiffOn ℝ 1 ϑ V)
    {p : ℕ+} {ψ : Point C.m → Point p} (hψ : ContDiffOn ℝ 1 ψ E)
    (hbψ : Bornology.IsBounded (ψ '' E)) (hdψ : C.S.DefMap E ψ)
    (hν : 0 < ν) (hτ : 0 < τ) :
    ∃ B ∈ C.family, B ⊆ V ∧ (∀ y ∈ B, C.a y * ‖fderiv ℝ ψ y‖ ≤ τ) ∧
      ∀ y ∈ B, C.a y * max ‖fderiv ℝ ϑ y‖ ‖fderiv ℝ φ y‖ ≤ (3 + 4 * (C.k.val : ℝ))⁻¹ * ν := by
  have hε : 0 < (3 + 4 * (C.k.val : ℝ))⁻¹ * ν := by positivity
  have restrict (q : ℕ+) {g : Point C.m → Point q} (hd : C.S.DefMap E g)
      (hb : Bornology.IsBounded (g '' E)) (hc : ContDiffOn ℝ 1 g V)
      {ε : ℝ} (h : 0 < ε) := clear_center C (q := q) hv hopen hc
        (hb.subset (image_mono hs)) (C.S.defMap_subset C.positiveDim q.pos hd hv.2.1 hs) h
  obtain ⟨D,hD,hd⟩ := restrict ⟨2,by decide⟩ hφ hbφ hcφ hε
  obtain ⟨K,hK,hk⟩ := restrict ⟨C.k.val+1,Nat.succ_pos _⟩ hϑ hbϑ hcϑ hε
  obtain ⟨L,hL,hl⟩ := restrict p hdψ hbψ (hψ.mono hs) hτ
  have ht := C.toWidth.complete_family
  refine ⟨_,ht.inter_mem hv (ht.inter_mem hL (ht.inter_mem hD hK)),
    inter_subset_left,fun _ h ↦ hl _ h.2.1,?_⟩
  rintro y ⟨hy,_,hy',hy''⟩
  change Point C.m at y
  rcases le_total ‖fderiv ℝ ϑ y‖ ‖fderiv ℝ φ y‖ with h|h
  · rw [max_eq_right h]
    exact hd y hy'
  · rw [max_eq_left h]
    exact hk y hy''

#print axioms clear_three

end DefinableGradient.Return.Central
