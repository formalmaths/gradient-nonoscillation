module

public import DefinableGradient.CoverCylinder
public import DefinableGradient.FourthCoordinate
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.Linarith

/-! # Choosing a coordinate projection on a differentiable hypersurface graph -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Cover
open OMinimal
variable {m : ℕ}

/-- Lemma 2.37 (pre:cover), transposition of the last coordinate with i. -/
def axisSwap (i : Fin (m + 1)) : Point (m + 1) ≃ₗᵢ[ℝ] Point (m + 1) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (Fin.last m) i).symm

/-- Lemma 2.37 (pre:cover), the pointwise coordinate formula for the transposition. -/
theorem axisSwap_apply (i : Fin (m + 1)) (z : Point (m + 1)) (k : Fin (m + 1)) :
    axisSwap i z k = z (Equiv.swap (Fin.last m) i k) := rfl

/-- Lemma 2.37 (pre:cover). Choose coefficients for the linear functional
taking a graph increment to its first-order error. -/
theorem graph_normal (D : Point m →L[ℝ] ℝ) :
    ∃ c : Fin (m + 1) → ℝ, c (Fin.last m) = 1 ∧ ∀ (x : Point m) (t : ℝ),
      (∑ i, c i * (concatenate x (singletonCoord t)) i) = t - D x := by
  let e := EuclideanSpace.basisFun (Fin m) ℝ
  let c := Fin.append (fun i ↦ -D (e i)) (fun _ : Fin 1 ↦ (1 : ℝ))
  refine ⟨c,Fin.append_right _ _ (0 : Fin 1),?_⟩
  intro x t
  have hD : (∑ i, x i * D (e i)) = D x := by
    have h := congrArg D (e.sum_repr x)
    simpa only [map_sum,map_smul,e,EuclideanSpace.basisFun_repr,smul_eq_mul] using h
  rw [Fin.sum_univ_add]
  simp only [c,concatenate,singletonCoord,ofLp_toLp,Fin.append_left,Fin.append_right,
    Fin.sum_univ_one,one_mul,neg_mul,Finset.sum_neg_distrib]
  rw [show (∑ i, D (e i) * x i) = D x by simpa only [mul_comm] using hD]
  ring

#print axioms axisSwap
#print axioms axisSwap_apply
#print axioms graph_normal

/-- Lemma 2.37 (pre:cover). If the last coefficient has maximum absolute
value and has size at least one, the first coordinates and the residual
linear form control the full norm. -/
theorem last_normal_bound (c : Fin (m + 1) → ℝ) (h : 1 ≤ |c (Fin.last m)|)
    (hmax : ∀ i, |c i| ≤ |c (Fin.last m)|) (z : Point (m + 1)) :
    ‖z‖ ≤ ((m : ℝ) + 1) * ‖fstCoord m 1 z‖ + |∑ i, c i * z i| := by
  let a := |c (Fin.last m)|
  let b := ‖fstCoord m 1 z‖
  let s := ∑ i : Fin m, c i.castSucc * z i.castSucc
  have hb : 0 ≤ b := norm_nonneg _
  have ha : 0 < a := zero_lt_one.trans_le h
  have hs : |s| ≤ (m : ℝ) * (a * b) := by
    rw [← Real.norm_eq_abs]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin m, a * b := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs,abs_mul]
        have hz : |z i.castSucc| ≤ b := by
          rw [← Real.norm_eq_abs]
          exact PiLp.norm_apply_le (fstCoord m 1 z) i
        exact mul_le_mul (hmax _) hz (abs_nonneg _) ha.le
      _ = _ := by simp
  have hlast : |z (Fin.last m)| ≤ (m : ℝ) * b + |∑ i, c i * z i| := by
    apply le_of_mul_le_mul_left _ ha
    rw [mul_add]
    change |c (Fin.last m)| * |z (Fin.last m)| ≤ _
    rw [← abs_mul]
    have hs' : |s| ≤ a * (m * b) := by simpa only [mul_left_comm a] using hs
    refine le_trans ?_ (add_le_add hs' (le_mul_of_one_le_left (abs_nonneg _) h))
    rw [Fin.sum_univ_castSucc]
    have ht := abs_sub_le (s + c (Fin.last m) * z (Fin.last m)) 0 s
    rw [sub_zero,zero_sub,abs_neg,add_sub_cancel_left,← add_comm |s|] at ht
    exact ht
  have hn : ‖z‖ ≤ b + |z (Fin.last m)| := by
    refine le_of_sq_le_sq ?_ (add_nonneg hb (abs_nonneg _))
    rw [last_square,add_sq,sq_abs]
    change b ^ 2 + z (Fin.last m) ^ 2 ≤ _
    linarith only [mul_nonneg hb (abs_nonneg (z (Fin.last m)))]
  change ‖z‖ ≤ ((m : ℝ) + 1) * b + _
  linarith only [hn,hlast]

#print axioms last_normal_bound

/-- Lemma 2.37 (pre:cover). Choose a coefficient of largest absolute value
and transpose its axis with the last coordinate. -/
theorem normal_axis (c : Fin (m + 1) → ℝ) (hc : c (Fin.last m) = 1) :
    ∃ i : Fin (m + 1), ∀ z : Point (m + 1),
      ‖z‖ ≤ ((m : ℝ) + 1) * ‖fstCoord m 1 (axisSwap i z)‖ + |∑ k, c k * z k| := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun k ↦ |c k|) Finset.univ_nonempty
  let σ := Equiv.swap (Fin.last m) i
  have he : σ (Fin.last m) = i := Equiv.swap_apply_left _ _
  have h₁ : 1 ≤ |c (σ (Fin.last m))| := by
    rw [he]
    simpa only [hc,abs_one] using hi (Fin.last m) (Finset.mem_univ _)
  have h₂ (k : Fin (m + 1)) : |c (σ k)| ≤ |c (σ (Fin.last m))| := by
    rw [he]
    exact hi _ (Finset.mem_univ _)
  refine ⟨i,fun z ↦ ?_⟩
  have hb := last_normal_bound (c ∘ σ) h₁ h₂ (axisSwap i z)
  rw [(axisSwap i).norm_map] at hb
  rw [← Equiv.sum_comp σ (fun k ↦ c k * z k)]
  exact hb

/-- Lemma 2.37 (pre:cover), alternative local orientation step for a
hypersurface. The dominating coordinate may vary with the base point. -/
theorem local_axis {f : Point m → ℝ} {x : Point m} (hf : DifferentiableAt ℝ f x) :
    ∃ i : Fin (m + 1), ∀ᶠ y in 𝓝 x,
      let z := concatenate x (singletonCoord (f x))
      let w := concatenate y (singletonCoord (f y))
      ‖w-z‖ ≤ 2 * ((m : ℝ) + 1) * ‖fstCoord m 1 (axisSwap i (w-z))‖ := by
  obtain ⟨c,hc,hD⟩ := graph_normal (fderiv ℝ f x)
  obtain ⟨i,hi⟩ := normal_axis c hc
  refine ⟨i,?_⟩
  filter_upwards [hf.hasFDerivAt.isLittleO.def (show 0 < (1 / 2 : ℝ) by norm_num)] with y hy
  let z := concatenate (y - x) (singletonCoord (f y - f x))
  have he : concatenate y (singletonCoord (f y)) - concatenate x (singletonCoord (f x)) = z :=
    Fourth.cat_sub _ _ _ _
  have he' : ‖y - x‖ ≤ ‖z‖ := Fourth.norm_first _ _
  have hb := hi z
  rw [show (∑ k, c k * z k) = f y - f x - fderiv ℝ f x (y - x) from hD _ _] at hb
  change ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ (1 / 2 : ℝ) * ‖y - x‖ at hy
  rw [Real.norm_eq_abs] at hy
  dsimp only
  rw [he]
  linarith only [hb,he',hy]

#print axioms normal_axis
#print axioms local_axis

end DefinableGradient.Cover
