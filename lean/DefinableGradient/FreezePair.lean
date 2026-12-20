module

public import DefinableGradient.FreezePerp

/-! # The frozen-metric pairing and its tangent part -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Freezing
open Matrix Barrier.NoReturn

variable (C : Normal) {u : Point C.m} {v : Point C.k} {A K : ℝ} {f : Point C.m}

/-- Lemma 3.11 (nri:freezing, eq:disk:pair), expand the bilinear difference
using the two prescribed derivative increments. -/
theorem pair_difference {p d : ℕ} (Y Z : Matrix (Fin d) (Fin p) ℝ) (M : Mat d)
    (D : Mat p) (x y : Point p) (e g : Point d)
    (hs : ∀ a b, ⟪a, chartAction M b⟫ = ⟪b, chartAction M a⟫)
    (hd : Yᵀ * M * Y = D)
    (hx : toEuclideanLin Z x = toEuclideanLin Y x + e)
    (hy : toEuclideanLin Z y = toEuclideanLin Y y + g) :
    ⟪x, toEuclideanLin (Zᵀ * M * Z - D) y⟫ =
    ⟪toEuclideanLin Z x, chartAction M g⟫ + ⟪toEuclideanLin Y y, chartAction M e⟫ := by
  rw [← hd,map_sub,LinearMap.sub_apply,inner_sub_right,← frame_gram_form,← frame_gram_form]
  change ⟪toEuclideanLin Z x, chartAction M (toEuclideanLin Z y)⟫ -
      ⟪toEuclideanLin Y x, chartAction M (toEuclideanLin Y y)⟫ = _
  rw [hy,map_add,inner_add_right,hx,inner_add_left,hs e (toEuclideanLin Y y)]
  rw [add_assoc,add_sub_cancel_left,add_comm]

#print axioms pair_difference
/-- Lemma 3.11 (nri:freezing, eq:disk:pair), the two terms left after
subtracting the zero-section metric. -/
theorem pair (h : (u, v) ∈ C.T) (f b : Point C.m) (l q : Point C.k) :
    let Z := pairJac C.Φ u v
    let M := C.M (C.P u)
    let Y := frozen C u
    ⟪concatenate f l, toEuclideanLin (Zᵀ * M * Z - diskDiag (C.g u) (1 : Mat C.k))
      (concatenate b q)⟫ =
    ⟪toEuclideanLin Z (concatenate f l), chartAction M (chartAction (fderiv ℝ C.N u b) v)⟫ +
    ⟪toEuclideanLin Y (concatenate b q), chartAction M (chartAction (fderiv ℝ C.N u f) v)⟫ := by
  have hu : u ∈ C.U := (C.tube.1 h).1
  exact pair_difference (frozen C u) (pairJac C.Φ u v) (C.M (C.P u)) _ _ _ _ _
    (symmetric C hu) (blocks C hu) (chart_apply C h f l) (chart_apply C h b q)

/-- Lemma 3.11 (nri:freezing), estimate the tangent part in eq:disk:pair
after exchanging f and b using eq:disk:tangent. -/
theorem tangent_bound (hc : ContDiffOn ℝ 1 (C.M ∘ C.P) C.U) (hu : u ∈ C.U)
    (hd : ‖fderiv ℝ C.P u‖ ≤ A) (hn : ‖C.N u‖ ≤ A) (hm : ‖C.M (C.P u)‖ ≤ A)
    (hk : ‖fderiv ℝ (C.M ∘ C.P) u‖ ≤ K) (hf : ‖f‖ ≤ 1) (b : Point C.m) (v : Point C.k) :
    |⟪fderiv ℝ C.P u b, chartAction (C.M (C.P u)) (chartAction (fderiv ℝ C.N u f) v)⟫| ≤
    A ^ 2 * ‖v‖ * (‖fderiv ℝ C.N u b‖ + 2 * K * ‖b‖) := by
  rw [tangent C hc hu b f v]
  have hb := ((fderiv ℝ C.P u).le_opNorm b).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg b))
  have hmb := ((fderiv ℝ (C.M ∘ C.P) u).le_opNorm b).trans
    (mul_le_mul_of_nonneg_right hk (norm_nonneg b))
  have h₁ := pairing (unit_apply hd hf) hm (chart_action_bound (fderiv ℝ C.N u b) v)
  have h₂ := pairing (unit_apply hd hf) hmb (action hn v)
  have h₃ := pairing hb (unit_apply hk hf) (action hn v)
  refine (abs_add_le _ _).trans ((add_le_add h₁
    ((abs_sub _ _).trans (add_le_add h₂ h₃))).trans_eq ?_)
  ring

#print axioms pair
#print axioms tangent_bound

end DefinableGradient.NormalChart.Freezing
