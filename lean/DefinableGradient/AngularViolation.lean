module

public import DefinableGradient.ScalarVelocity
public import DefinableGradient.CoverSectionChoice

/-! # Violating directions on a negative level -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace DefinableGradient.Barrier
open OMinimal Formula Minimum Cover

/-- Lemma 2.56 (nri:s2:angular), nri:s2:violation with its parameter ranges. -/
def violations {k : ℕ+} (R A : ℝ) (G : Point k → ℝ) (z : Point (1 + 1)) :
    Set (Point k) :=
  let a := fstCoord 1 1 z 0
  let r := last 1 1 z 0
  {w | a ∈ Ioo 0 1 ∧ r ∈ Ioo 0 R ∧ ‖w‖ = 1 ∧ G (r • w) = -r ^ 2 / a ∧
    ‖gradient G (r • w) - ⟪w, gradient G (r • w)⟫ • w‖ < r * Real.sqrt A * a⁻¹}

/-- Lemma 2.56 (nri:s2:angular). The squared projection is polynomial
in the unit direction and the value of the gradient. -/
theorem projection_term {n k : ℕ} {w g : Point n → Point k} (hw : Tuple w)
    (hg : Tuple g) : Term (fun x ↦ ‖g x - ⟪w x,g x⟫ • w x‖ ^ 2) := by
  apply Tuple.sq
  apply hg.sub
  have hi : Term (fun x ↦ ⟪w x,g x⟫) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    exact Term.sum (p := fun i x ↦ g x i * w x i) (fun i ↦ (hg i).mul (hw i))
  exact fun i ↦ hi.mul (hw i)

/-- Lemma 2.56 (nri:s2:angular). On the positive parameter range
clearing the denominators gives two polynomial tests on the graph values. -/
theorem violation_iff {k : ℕ+} {R A a r : ℝ} (hA : 0 < A) (G : Point k → ℝ)
    (w : Point k) (ha : a ∈ Ioo 0 1) (hr : r ∈ Ioo 0 R) :
    (G (r • w) = -r ^ 2 / a ∧
      ‖gradient G (r • w) - ⟪w,gradient G (r • w)⟫ • w‖ < r * Real.sqrt A * a⁻¹) ↔
    (G (r • w) * a = 0 - r ^ 2 ∧
      ‖gradient G (r • w) - ⟪w,gradient G (r • w)⟫ • w‖ ^ 2 * a ^ 2 <
        (r * Real.sqrt A) ^ 2) := by
  rw [← mul_pow, sq_lt_sq₀ (mul_nonneg (norm_nonneg _) ha.1.le) 
    (mul_pos hr.1 (Real.sqrt_pos.mpr hA)).le,
    ← lt_div_iff₀ ha.1, div_eq_mul_inv, zero_sub]
  exact and_congr ((eq_div_iff ha.1.ne')) Iff.rfl

/-- Lemma 2.56 (nri:s2:angular). The family of
violating directions is definable on the original open ball. -/
theorem violations_def {S : OMinimal} {k : ℕ+} {R A : ℝ} (hA : 0 < A)
    {G : Point k → ℝ} (hc : ContDiffOn ℝ 1 G (Metric.ball 0 R))
    (hg : S.DefScalar (Metric.ball 0 R) G) : Fibers S (violations R A G) := by
  let n := 2 + k.val
  let a := (first 1 1 0).lift k.val
  let r := (second 1 1 0).lift k.val
  let w := second 2 k.val
  have y : Tuple (fun z : Point n ↦ last 1 1 (fstCoord 2 k z) 0 • last 2 k z) :=
    fun i ↦ r.mul (w i)
  have test := exists_real (by dsimp [n]; omega : 0 < n)
    (P := fun z t ↦ ((last 1 1 (fstCoord 2 k z) 0 • last 2 k z) ∈ Metric.ball 0 R ∧
      t = G (last 1 1 (fstCoord 2 k z) 0 • last 2 k z)) ∧
      t * fstCoord 1 1 (fstCoord 2 k z) 0 = 0 - (last 1 1 (fstCoord 2 k z) 0) ^ 2)
    ((scalar hg (Nat.succ_pos _) k.pos (y.lift 1) (second n 1 0)).conj
      (((second n 1 0).mul (a.lift 1)).eq ((Formula.const 0).sub (r.lift 1).sq) S))
  have slope := exists_point (by dsimp [n]; omega : 0 < n) k.pos
    (P := fun z g ↦ ((last 1 1 (fstCoord 2 k z) 0 • last 2 k z) ∈ Metric.ball 0 R ∧
      g = gradient G (last 1 1 (fstCoord 2 k z) 0 • last 2 k z)) ∧
      ‖g - ⟪last 2 k z,g⟫ • last 2 k z‖ ^ 2 * (fstCoord 1 1 (fstCoord 2 k z) 0) ^ 2 <
        (last 1 1 (fstCoord 2 k z) 0 * Real.sqrt A) ^ 2)
    ((graph (gradient_def S Metric.isOpen_ball hc hg) (Nat.add_pos_right _ k.pos) k.pos
      (y.lift k) (second n k)).conj (((projection_term (w.lift k) (second n k)).mul
        (a.lift k).sq).lt (((r.lift k).mul (Formula.const _)).sq) S))
  apply iff_test ((a.inSet S (convex_Ioo 0 1)).conj ((r.inSet S (convex_Ioo 0 R)).conj
    ((w.sq.eq (Formula.const 1) S).conj (test.conj slope))))
  intro z
  constructor
  · rintro ⟨ha,hr,hw,⟨_,⟨_,rfl⟩,he⟩,_,⟨_,rfl⟩,hs⟩
    have hunit : ‖last 2 k z‖ = 1 := by nlinarith [norm_nonneg (last 2 k z)]
    exact ⟨ha,hr,hunit,(violation_iff hA G _ ha hr).mpr ⟨he,hs⟩⟩
  · rintro ⟨ha,hr,hw,he,hs⟩
    have hball : last 1 1 (fstCoord 2 k z) 0 • last 2 k z ∈ Metric.ball 0 R := by
      rw [Metric.mem_ball,dist_zero_right,norm_smul,hw,mul_one,Real.norm_of_nonneg hr.1.le]
      exact hr.2
    have H := (violation_iff hA G _ ha hr).mp ⟨he,hs⟩
    exact ⟨ha,hr,by rw [hw]; norm_num,⟨_,⟨hball,rfl⟩,H.1⟩,_,⟨hball,rfl⟩,H.2⟩

#print axioms violations_def
end DefinableGradient.Barrier
