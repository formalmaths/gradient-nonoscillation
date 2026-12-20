module

public import DefinableGradient.CapHessOpen

/-! # The sign condition as a polynomial test on matrix entries -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Cap.Boundary
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp FrameCalc
variable {k d : ℕ} {S : OMinimal}

/-- Lemma 5.16 (lem:cap-hessian, eq:cap-sign-test).
The sign inequalities with specified matrix and covector values. -/
def witness (Y θ e : ℝ) (G A B : Mat d) (u : Point d) (s : ℝ) (v : Point d) : Prop :=
  let t := u.ofLp ⬝ᵥ v.ofLp - s
  let r := residual B u v
  √(v.ofLp ⬝ᵥ (G *ᵥ v.ofLp)) < Y ∧ 0 < e * t ∧
    √(r.ofLp ⬝ᵥ (A *ᵥ r.ofLp)) < θ * |t|

/-- Lemma 5.16 (lem:cap-hessian, eq:cap-sign-test).
The quadratic form in either norm is polynomial in its inputs. -/
theorem quadratic {G : Point k → Mat d} {v : Point k → Point d}
    (hg : Terms G) (hv : Tuple v) :
    Term (fun i ↦ (v i).ofLp ⬝ᵥ (G i *ᵥ (v i).ofLp)) :=
  Term.sum (p := fun j i ↦ v i j * (G i *ᵥ (v i).ofLp) j) (fun j ↦
    (hv j).mul (Term.sum (p := fun a i ↦ G i j a * v i a) fun a ↦ (hg j a).mul (hv a)))

/-- Lemma 5.16 (lem:cap-hessian, eq:cap-sign-test).
Polynomial test after squaring the positive thresholds.
The signed inequality excludes a zero threshold in the dual norm. -/
theorem witness_test (S : OMinimal) {Y θ : ℝ} (hY : 0 < Y) (hθ : 0 < θ) (e : ℝ)
    {G A B : Point k → Mat d} {u v : Point k → Point d} {s : Point k → ℝ}
    (hg : Terms G) (ha : Terms A) (hb : Terms B) (hu : Tuple u) (hs : Term s) (hv : Tuple v) :
    Test S (fun i ↦ witness Y θ e (G i) (A i) (B i) (u i) (s i) (v i)) := by
  let t := fun i ↦ (u i).ofLp ⬝ᵥ (v i).ofLp - s i
  have ht : Term t :=
    (Term.sum (p := fun a i ↦ u i a * v i a) (fun a ↦ (hu a).mul (hv a))).sub hs
  have hr : Tuple (fun i ↦ residual (B i) (u i) (v i)) :=
    fun j ↦ (Term.sum (p := fun a i ↦ v i a * B i a j)
      (fun a ↦ (hv a).mul (hb a j))).sub (hu j)
  apply iff_test (((quadratic hg hv).lt (Formula.const (Y^2)) S).conj
    (((Formula.const 0).lt ((Formula.const e).mul ht) S).conj
      ((quadratic ha hr).lt ((Formula.const (θ^2)).mul ht.sq) S)))
  intro i
  unfold witness
  dsimp only
  rw [Real.sqrt_lt' hY]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hp
  have hn := (mul_ne_zero_iff.mp hp.ne').2
  rw [Real.sqrt_lt' (mul_pos hθ (abs_pos.mpr hn)),mul_pow,sq_abs]

#print axioms witness
#print axioms quadratic
#print axioms witness_test

end DefinableGradient.Cap.Boundary
