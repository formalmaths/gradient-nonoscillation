module

public import DefinableGradient.AnnularData
public import DefinableGradient.Quantifiers
public import DefinableGradient.AmbientMetric

/-! # Definability of the oriented inversion and translation charts -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.AnnularEnd
variable {S : OMinimal} {n : ℕ+} {U : Set (Point n)} {M : Point n → Mat n}
  {J : Set ℝ} {θ : ℝ → Point n} {z : ℝ} (d : AnnularEnd S (n := n) U M J θ z)
open Formula Minimum OMinimal

/-- Proposition 7.3 (nri:annular), the chart domain. -/
theorem W_def : S.DefSet d.W := by
  by_cases h : d.v = 1
  · simpa [W, h, Test] using Test.true_test S n
  · simpa [W, h, Set.compl_def] using S.complement (S.defSingleton (0 : Point n))

/-- Proposition 7.3 (nri:annular), clear the denominator in both cases. -/
def den (y : Point n) := if d.v = 1 then (1 : ℝ) else ‖y‖ ^ 2

theorem den_term {k : ℕ} {x : Point k → Point n} (hx : Tuple x) :
    Term (fun t ↦ d.den (x t)) := by
  by_cases h : d.v = 1
  · simpa only [den, ite_eq_left h] using (Formula.const (k := k) 1)
  · simpa only [den, ite_eq_right h] using hx.sq

theorem den_value {y : Point n} (hy : y ∈ d.W) :
    d.den y ≠ 0 ∧ ‖y‖ ^ (d.v - 1) = (d.den y)⁻¹ := by
  rcases d.hv with h | h
  · have hne := hy.resolve_left (by rw [h]; norm_num)
    have he : d.v - 1 = -2 := by rw [h]; norm_num
    rw [he, Real.rpow_neg (norm_nonneg _), Real.rpow_two]
    have hden : d.den y = ‖y‖ ^ 2 := by norm_num [den, h]
    rw [hden]
    exact ⟨pow_ne_zero 2 (norm_ne_zero_iff.mpr hne), rfl⟩
  · simp [h, den]

/-- Proposition 7.3 (nri:annular), a polynomial test for the graph of φ. -/
theorem φ_test {k : ℕ} (hk : 0 < k) {x y : Point k → Point n} (hx : Tuple x) (hy : Tuple y) :
    Test S (fun t ↦ x t ∈ d.W ∧ y t = d.φ (x t)) := by
  have hprod : Tuple (fun t ↦ d.den (x t) • y t) :=
    fun i ↦ (d.den_term hx).mul (hy i)
  apply iff_test ((hx.mem hk n.pos d.W_def).conj (hprod.eq hx S))
  intro t
  apply and_congr_right
  intro ht
  obtain ⟨hne, hev⟩ := d.den_value ht
  rw [(d.chart _ ht).1, hev, eq_inv_smul_iff₀ hne]

/-- Proposition 7.3 (nri:annular), eq:end-involution. -/
theorem φ_def : S.DefMap d.W d.φ :=
  map_of_test (d.φ_test (Nat.add_pos_left n.pos _) (first _ _) (second _ _))

/-- Proposition 7.3 (nri:annular), polynomial test for the translated graph. -/
theorem j_test {k : ℕ} (hk : 0 < k) {x y : Point k → Point n} (hx : Tuple x) (hy : Tuple y) :
    Test S (fun t ↦ x t ∈ d.W ∧ y t = d.j (x t)) := by
  have hp : Tuple (fun _ : Point k ↦ d.p) := fun i ↦ Formula.const (d.p i)
  apply iff_test (d.φ_test hk hx (hy.sub hp))
  intro t
  rw [sub_eq_iff_eq_add', j]

/-- Proposition 7.3 (nri:annular), domain and pullback of a definable set. -/
theorem pullback {A : Set (Point n)} (ha : S.DefSet A) :
    S.DefSet {y ∈ d.W | d.j y ∈ A} := by
  have hk := Nat.add_pos_left n.pos n.val
  have h : Test S (fun y ↦ ∃ x, (y ∈ d.W ∧ x = d.j y) ∧ x ∈ A) :=
    exists_point n.pos n.pos
      (P := fun y x ↦ (y ∈ d.W ∧ x = d.j y) ∧ x ∈ A)
      ((d.j_test hk (first _ _) (second _ _)).conj ((second _ _).mem hk n.pos ha))
  apply iff_test (Q := fun y ↦ y ∈ d.W ∧ d.j y ∈ A) h
  intro y
  exact ⟨fun ⟨_, ⟨hy, he⟩, hx⟩ ↦ ⟨hy, he ▸ hx⟩, fun ⟨hy, hx⟩ ↦ ⟨_, ⟨hy, rfl⟩, hx⟩⟩

theorem E_def {A : Set (Point n)} (hau : A ⊆ U) (ha : S.DefSet A) : S.DefSet (d.E A) := by
  have he : d.E A = {y ∈ d.W | d.j y ∈ A} := by
    ext y
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, hau h.2⟩, h.2⟩⟩
  rw [he]
  exact d.pullback ha

/-- Proposition 7.3 (nri:annular), project the intermediate graph coordinate
in the composition with the signed potential. -/
theorem G_def {F : Point n → ℝ} (hf : S.DefScalar U F) : S.DefScalar d.V (d.G F) := by
  let k := n.val + 1
  have hk : 0 < k := Nat.succ_pos _
  have ht := Nat.add_pos_left hk n.val
  let f := fun x ↦ z * F x
  have hdf : S.DefScalar U f := S.defScaled (n := n) hf z
  let P := fun (t : Point k) x ↦
    (fstCoord n.val 1 t ∈ d.W ∧ x = d.j (fstCoord n.val 1 t)) ∧
      (x ∈ U ∧ last n.val 1 t 0 = f x)
  have h : Test S (fun t ↦ ∃ x, P t x) :=
    exists_point hk n.pos (P := P)
      ((d.j_test ht ((first n.val 1).lift n.val) (second k n.val)).conj
        (scalar hdf ht n.pos (second k n.val) (((second n.val 1) 0).lift n.val)))
  apply scalar_of_test
  apply iff_test h
  intro t
  constructor
  · rintro ⟨x, ⟨hy, rfl⟩, hu, he⟩
    exact ⟨⟨hy, hu⟩, he⟩
  · rintro ⟨⟨hy, hu⟩, he⟩
    exact ⟨_, ⟨hy, rfl⟩, hu, he⟩

/-- Proposition 7.3 (nri:annular), the auxiliary orthogonal field is
definable on its full chart domain, independently of M. -/
theorem Q_def : S.DefMatrix d.W d.Q := by
  let m := n.val * n.val
  let x := fstCoord n.val m
  let y := last n.val m
  have hx : Tuple x := first _ _
  have hy : Tuple y := second _ _
  let C := fun (p : Point n) (i : Fin m) ↦
    (1 : Mat n) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 * d.den p +
      (d.v - 1) * (p (finProdFinEquiv.symm i).1 * p (finProdFinEquiv.symm i).2)
  have htest : Test S (fun t ↦ ∀ i : Fin m, y t i * d.den (x t) = C (x t) i) := by
    apply Test.all (fun i t ↦ y t i * d.den (x t) = C (x t) i)
    intro i
    exact ((hy i).mul (d.den_term hx)).eq
      (((Formula.const _).mul (d.den_term hx)).add
        ((Formula.const _).mul ((hx _).mul (hx _)))) S
  unfold OMinimal.DefMatrix
  apply map_of_test
  apply iff_test ((hx.mem (Nat.add_pos_left n.pos m) n.pos d.W_def).conj htest)
  intro t
  apply and_congr_right
  intro ht
  obtain ⟨hne, hev⟩ := d.den_value ht
  have he (i : Fin m) :
      d.Q (x t) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 *
      d.den (x t) = C (x t) i := by
    rw [(d.chart _ ht).2, hev, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
    unfold C
    simp only [smul_eq_mul]
    field_simp
  constructor
  · intro h
    apply PiLp.ext
    intro i
    exact mul_right_cancel₀ hne ((h i).trans (he i).symm)
  · intro h i
    have hh := congrArg (fun v : Point m ↦ v i * d.den (x t)) h
    exact hh.trans (he i)

#print axioms Q_def
#print axioms φ_def
#print axioms G_def
#print axioms E_def

end DefinableGradient.AnnularEnd
