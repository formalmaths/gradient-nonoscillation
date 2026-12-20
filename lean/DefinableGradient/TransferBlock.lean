module

public import DefinableGradient.RankFrame
public import DefinableGradient.RankJacobian
public import DefinableGradient.InverseVariation
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith

/-! # The inverse normal block in Lemma 2.47 -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.NormalChart
open Formula Minimum OMinimal

variable {𝓢 : OMinimal} {m : ℕ} {p k : ℕ+} {H : ℝ}
  {δ : Point m → ℝ} {U : Set (Point m)} {h : Point m → Point k}
  {N : Point m → Matrix (Fin (m + k.val)) (Fin k) ℝ}
  {P : Point m → Point (m + k.val)} {S : Point m → Mat (m + k.val)}
  {Φ : Point m × Point k → Point (m + k.val)}

/-- Lemma 2.47 (eq:chart:normalblock). The vertical restriction of
the inverse block matrix, with the original Euclidean projections. -/
def normalBlock (m : ℕ) (k : ℕ+) (S : Mat (m + k.val)) : Mat k :=
  (ExactGraph.insertion m k)ᵀ * S⁻¹ * ExactGraph.insertion m k

/-- Lemma 2.47 (eq:chart:normalblock), rectangular matrix products. -/
theorem rectangular_action {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (B : Matrix (Fin b) (Fin c) ℝ) (x : Point c) :
    toEuclideanLin (A * B) x = toEuclideanLin A (toEuclideanLin B x) := by
  apply WithLp.ofLp_injective
  exact (mulVec_mulVec x.ofLp A B).symm

/-- Lemma 2.47 (eq:chart:normalblock), the transpose of vertical
insertion extracts the last coordinates. -/
theorem insertion_transpose (m : ℕ) (k : ℕ+) (x : Point (m + k.val)) :
    toEuclideanLin (ExactGraph.insertion m k)ᵀ x = (unpack m k.val x).2 := by
  obtain ⟨⟨s,t⟩, rfl⟩ := (unpack m k.val).symm.surjective x
  change toEuclideanLin (ExactGraph.insertion m k)ᵀ (concatenate s t) =
    (unpack m k.val (concatenate s t)).2
  rw [unpack_cat, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  apply ext_inner_right ℝ
  intro v
  rw [LinearMap.adjoint_inner_left, ExactGraph.insertion_eq]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_add,
    concatenate, Fin.append_left, Fin.append_right]

/-- Lemma 2.47 (eq:chart:normalblock), action of the normal block on w. -/
theorem normalBlock_apply (m : ℕ) (k : ℕ+) (S : Mat (m + k.val)) (w : Point k) :
    toEuclideanLin (normalBlock m k S) w =
      (unpack m k.val (toEuclideanLin S⁻¹ (concatenate (0 : Point m) w))).2 := by
  rw [normalBlock, rectangular_action, rectangular_action, ExactGraph.insertion_eq,
    insertion_transpose]

/-- Lemma 2.47 (eq:chart:normalblock), differentiate the graph on U. -/
theorem ChartBounds.tangent (hb : ChartBounds 𝓢 m p k H δ U h N P S Φ)
    (ho : IsOpen U) (u) (hu : u ∈ U) (s : Point m) :
    fderiv ℝ P u s = concatenate s (toEuclideanLin (jacobian h u) s) := by
  have hn : ((p.val + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by simp
  have hdP := ((hb.regularP.differentiableOn hn).differentiableAt (ho.mem_nhds hu)).hasFDerivAt
  have hdh := ((hb.regularH.differentiableOn hn).differentiableAt (ho.mem_nhds hu)).hasFDerivAt
  have hd := ((unpack m k.val).hasFDerivAt.comp u hdP)
  have hpair := (hasFDerivAt_id u).prodMk hdh
  have he := hd.congr_of_eventuallyEq (f₁ := fun x ↦ (x, h x)) (by
    filter_upwards [ho.mem_nhds hu] with x hx
    simp only [Function.comp_apply, hb.graph x hx, unpack_cat])
  apply (unpack m k.val).injective
  rw [unpack_cat, jacobian, LinearEquiv.apply_symm_apply]
  exact DFunLike.congr_fun (he.unique hpair) s

/-- Lemma 2.47 (eq:chart:normalblock), the row (-Dh, I) annihilates
the tangent vectors to the base graph. -/
theorem normal_row_apply (A : Matrix (Fin k) (Fin m) ℝ) (s : Point m) (t : Point k) :
    toEuclideanLin (columns (-A) (1 : Mat k)) (concatenate s t) =
      -toEuclideanLin A s + t := by
  rw [columns_action, map_neg, LinearMap.neg_apply, Rotation.act_one]

/-- Lemma 2.47 (eq:chart:normalblock), multiply the block equation
on the left by (-Dh,I) and on the right by the inverse and E. -/
theorem ChartBounds.normal_product (hb : ChartBounds 𝓢 m p k H δ U h N P S Φ)
    (ho : IsOpen U) (u) (hu : u ∈ U) :
    columns (-(jacobian h u)) (1 : Mat k) * N u * normalBlock m k (S u) = 1 := by
  let R := columns (-(jacobian h u)) (1 : Mat k)
  have hkill (z : Point (m + k.val)) :
      toEuclideanLin R (toEuclideanLin (S u) z) =
        toEuclideanLin (R * N u) (unpack m k.val z).2 := by
    obtain ⟨⟨s,t⟩, rfl⟩ := (unpack m k.val).symm.surjective z
    change toEuclideanLin R (chartAction (S u) (concatenate s t)) =
      toEuclideanLin (R * N u) (unpack m k.val (concatenate s t)).2
    rw [unpack_cat, hb.block_apply u hu, hb.tangent ho u hu, map_add, rectangular_action]
    unfold R
    rw [normal_row_apply, neg_add_cancel, zero_add]
    rfl
  apply Matrix.toEuclideanLin.injective
  ext1 v
  rw [rectangular_action, normalBlock_apply, ← hkill, ← Rotation.act_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hb.nonsingular u hu)), Rotation.act_one,
    Rotation.act_one]
  unfold R
  rw [normal_row_apply, map_zero, neg_zero, zero_add]

#print axioms normalBlock
#print axioms rectangular_action
#print axioms insertion_transpose
#print axioms normalBlock_apply
#print axioms ChartBounds.tangent
#print axioms normal_row_apply
#print axioms ChartBounds.normal_product

/-- Lemma 2.47 (eq:chart:normalblock), norm estimates for the normal
frame, the graph derivative and the inverse of S. -/
theorem ChartBounds.normal_components (hb : ChartBounds 𝓢 m p k H δ U h N P S Φ)
    (ho : IsOpen U) (u) (hu : u ∈ U) :
    ‖(S u)⁻¹‖ ≤ H ∧
    (∀ s : Point m, ‖toEuclideanLin (jacobian h u) s‖ ≤ H * ‖s‖) ∧
    ∀ v : Point k, ‖toEuclideanLin (N u) v‖ ≤ H * ‖v‖ := by
  have h := hb.estimate u hu
  have h0 := mul_nonneg (hb.range u).1 (add_nonneg
    (norm_nonneg (fderiv ℝ (fderiv ℝ P) u)) (norm_nonneg (fderiv ℝ N u)))
  have hs : ‖S u‖ ≤ H := by linarith [norm_nonneg ((S u)⁻¹)]
  have hsi : ‖(S u)⁻¹‖ ≤ H := by linarith [norm_nonneg (S u)]
  have hbound (s : Point m) (t : Point k) := (chart_action_bound (S u) (concatenate s t)).trans
    (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  refine ⟨hsi, ?_, ?_⟩
  · intro s
    have he := hbound s 0
    have hz : ‖concatenate s (0 : Point k)‖ = ‖s‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Fourth.norm_cat,
        norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    rw [hb.block_apply u hu, map_zero, add_zero, hb.tangent ho u hu, hz] at he
    exact (chart_second_bound _ _).trans he
  · intro v
    have he := hbound 0 v
    have hz : ‖concatenate (0 : Point m) v‖ = ‖v‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Fourth.norm_cat,
        norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
    rw [hb.block_apply u hu, map_zero, zero_add, hz] at he
    exact he

/-- Lemma 2.47 (eq:chart:normalblock), nonsingularity, the displayed
inverse formula, and its norm bound. -/
theorem ChartBounds.normal_inverse (hb : ChartBounds 𝓢 m p k H δ U h N P S Φ)
    (ho : IsOpen U) (u) (hu : u ∈ U) :
    (normalBlock m k (S u)).det ≠ 0 ∧
    (normalBlock m k (S u))⁻¹ = columns (-(jacobian h u)) (1 : Mat k) * N u ∧
    ‖(normalBlock m k (S u))⁻¹‖ ≤ 2 * H ^ 2 := by
  have hprod := hb.normal_product ho u hu
  have hinv := Matrix.inv_eq_left_inv hprod
  refine ⟨Matrix.det_ne_zero_of_left_inverse hprod, hinv, ?_⟩
  obtain ⟨_, hd, hn⟩ := hb.normal_components ho u hu
  have hH := zero_lt_one.trans_le hb.bound
  rw [hinv, Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let R := columns (-(jacobian h u)) (1 : Mat k)
  have hr (z : Point (m + k.val)) : ‖toEuclideanLin R z‖ ≤ 2 * H * ‖z‖ := by
    obtain ⟨⟨s,t⟩, rfl⟩ := (unpack m k.val).symm.surjective z
    change ‖toEuclideanLin R (concatenate s t)‖ ≤ 2 * H * ‖concatenate s t‖
    unfold R
    rw [normal_row_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    have hs := (hd s).trans (mul_le_mul_of_nonneg_left (Fourth.norm_first s t) hH.le)
    have ht := (chart_second_bound s t).trans (le_mul_of_one_le_left (norm_nonneg _) hb.bound)
    linarith only [hs, ht]
  change ‖toEuclideanLin (R * N u) v‖ ≤ _
  rw [rectangular_action]
  exact (hr _).trans ((mul_le_mul_of_nonneg_left (hn _) (by positivity)).trans_eq (by ring))

/-- Lemma 2.47 (eq:chart:normalblock). Both estimates needed for the
passage to the limit. The first estimate retains the sharper constant H. -/
theorem ChartBounds.normal_bounds (hb : ChartBounds 𝓢 m p k H δ U h N P S Φ)
    (ho : IsOpen U) (u) (hu : u ∈ U) :
    ‖normalBlock m k (S u)‖ ≤ H ∧
    ∀ v, ‖v‖ ≤ 2 * H ^ 2 * ‖toEuclideanLin (normalBlock m k (S u)) v‖ := by
  constructor
  · rw [Matrix.l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hb.bound)
    intro v
    change ‖toEuclideanLin (normalBlock m k (S u)) v‖ ≤ _
    rw [normalBlock_apply]
    have hproj (z : Point (m + k.val)) : ‖(unpack m k.val z).2‖ ≤ ‖z‖ := by
      simpa only [cat_unpack] using chart_second_bound (unpack m k.val z).1 (unpack m k.val z).2
    have hz : ‖concatenate (0 : Point m) v‖ = ‖v‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Fourth.norm_cat,
        norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
    refine (hproj _).trans ((chart_action_bound _ _).trans ?_)
    rw [hz]
    exact mul_le_mul_of_nonneg_right (hb.normal_components ho u hu).1 (norm_nonneg _)
  · intro v
    let A := normalBlock m k (S u)
    obtain ⟨hdet, _, hnorm⟩ := hb.normal_inverse ho u hu
    have he : chartAction A⁻¹ (toEuclideanLin A v) = v := by
      change toEuclideanLin A⁻¹ (toEuclideanLin A v) = _
      rw [← Rotation.act_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
        Rotation.act_one]
    exact (congrArg (fun w ↦ ‖w‖) he.symm).le.trans
      ((chart_action_bound _ _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)))

#print axioms ChartBounds.normal_components
#print axioms ChartBounds.normal_inverse
#print axioms ChartBounds.normal_bounds

/-- Lemma 2.47 (eq:chart:normalblock), the identity specifying the
inverse matrix is polynomial in the entries of Dh, N and the candidate L. -/
theorem normal_product_test {a : ℕ} (𝓢 : OMinimal) (m : ℕ) (k : ℕ+)
    {u : Point a → Point (k.val * m)} {v : Point a → Point ((m + k.val) * k.val)}
    {w : Point a → Point (k.val * k.val)} (hu : Tuple u) (hv : Tuple v) (hw : Tuple w) :
    Test 𝓢 (fun z ↦ columns (-(unflat k.val m (u z))) (1 : Mat k) *
      unflat (m + k.val) k.val (v z) * unflat k.val k.val (w z) = 1) := by
  let A := fun z ↦ columns (-(unflat k.val m (u z))) (1 : Mat k)
  let B := fun z ↦ unflat (m + k.val) k.val (v z)
  let C := fun z ↦ unflat k.val k.val (w z)
  have ha (i : Fin k) (j : Fin (m + k.val)) : Term (fun z ↦ A z i j) := by
    cases j using Fin.addCases with
    | left l =>
      simp only [A, columns, Fin.append_left, Matrix.neg_apply]
      simpa only [zero_sub] using! (Formula.const 0).sub (hu (finProdFinEquiv (i,l)))
    | right l =>
      simp only [A, columns, Fin.append_right]
      exact Formula.const _
  have hab (i j : Fin k) : Term (fun z ↦ (A z * B z) i j) :=
    Term.sum (p := fun l z ↦ A z i l * B z l j)
      (fun l ↦ (ha i l).mul (hv (finProdFinEquiv (l,j))))
  have habc (i j : Fin k) : Term (fun z ↦ (A z * B z * C z) i j) :=
    Term.sum (p := fun l z ↦ (A z * B z) i l * C z l j)
      (fun l ↦ (hab i l).mul (hw (finProdFinEquiv (l,j))))
  apply iff_test (Test.all _ (fun i ↦ Test.all _ (fun j ↦
    (habc i j).eq (Formula.const ((1 : Mat k) i j)) 𝓢)))
  intro z
  exact ⟨fun h ↦ Matrix.ext h, fun h i j ↦ congrArg (fun A : Mat k ↦ A i j) h⟩

/-- Lemma 2.47 (eq:chart:normalblock), the normal block is definable.
For positive m project out the definable Jacobian of h and the frame N.
For m = 0 use the direct empty or singleton graph. -/
theorem ChartBounds.normal_def (hb : ChartBounds 𝓢 m p k H δ U h N P S Φ)
    (ho : IsOpen U) (hu : 𝓢.DefSet U) :
    𝓢.DefMap U (fun u ↦ flatten (normalBlock m k (S u))) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact RankAux.point_def _ _ _
  have hd := RankAux.jacobian_def k.pos ho hb.definableH
    (hb.regularH.of_le (by exact_mod_cast Nat.succ_pos p.val))
  let a := k.val * m
  let c := (m + k.val) * k.val
  let d := m + k.val * k.val
  have hd' : 0 < d := Nat.add_pos_left hm _
  have ha : 0 < a := Nat.mul_pos k.pos hm
  have hc : 0 < c := Nat.mul_pos (Nat.add_pos_right _ k.pos) k.pos
  let x := fstCoord m (k.val * k.val)
  let y := last m (k.val * k.val)
  have ht : Test 𝓢 (fun z ↦ ∃ A : Point a,
      (x z ∈ U ∧ A = flatten (jacobian h (x z))) ∧ ∃ B : Point c,
      (x z ∈ U ∧ B = flatten (N (x z))) ∧
      columns (-(unflat k.val m A)) (1 : Mat k) * unflat (m + k.val) k.val B *
        unflat k.val k.val (y z) = 1) := by
    apply exists_point hd' ha
    have hda := Nat.add_pos_left hd' a
    apply Test.conj (Formula.graph hd hda hm ((first m (k.val * k.val)).lift a) (second d a))
    apply exists_point hda hc
    exact (Formula.graph hb.definableN (Nat.add_pos_left hda c) hm
      (((first m (k.val * k.val)).lift a).lift c) (second _ _)).conj
      (normal_product_test 𝓢 m k ((second d a).lift c) (second _ _)
        (((second m (k.val * k.val)).lift a).lift c))
  apply map_of_test
  apply iff_test (((first m (k.val * k.val)).mem hd' hm hu).conj ht)
  intro z
  apply and_congr_right
  intro hx
  have he := hb.normal_product ho (x z) hx
  constructor
  · rintro ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, hh⟩
    rw [unflat_flatten, unflat_flatten] at hh
    have heq := (Matrix.inv_eq_right_inv hh).symm.trans (Matrix.inv_eq_right_inv he)
    change y z = flatten _
    rw [← heq]
    ext i
    exact congrArg (fun j ↦ y z j) (finProdFinEquiv.apply_symm_apply i).symm
  · intro hy
    refine ⟨_, ⟨hx, rfl⟩, _, ⟨hx, rfl⟩, ?_⟩
    change y z = flatten (normalBlock m k (S (x z))) at hy
    rw [hy, unflat_flatten, unflat_flatten, unflat_flatten]
    exact he

#print axioms normal_product_test
#print axioms ChartBounds.normal_def

end DefinableGradient.NormalChart
