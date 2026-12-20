module

public import DefinableGradient.OpenDomains
public import DefinableGradient.Minimum
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.Linarith

/-!
# The two Euclidean charts at an oriented end

Theorem 1.1 (thm:finite-union).
A bounded subsequence gives a finite chart. If the norm tends to infinity
then inversion gives a chart centered at zero. No definability of θ is assumed.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

namespace DefinableGradient

variable {n : ℕ+} {I : Set ℝ} {s z : ℝ}

/-- Theorem 1.1 (thm:finite-union). Equation eq:euclidean-chart with the singleton indicator at
the center. -/
def euclideanChart {d : ℕ} (p : Point d) (v : ℝ) (x : Point d) : Point d :=
  (‖x - p‖ + ({p} : Set (Point d)).indicator (fun _ ↦ (1 : ℝ)) x) ^ (v - 1) • (x - p)

/-- Theorem 1.1 (thm:finite-union). Value of the chart at the center. -/
theorem euclideanChart_center (p : Point n) (v : ℝ) : euclideanChart p v p = 0 := by
  simp [euclideanChart]

/-- Theorem 1.1 (thm:finite-union). Formula on the punctured domain. -/
theorem euclideanChart_off {p x : Point n} (v : ℝ) (hx : x ≠ p) :
    euclideanChart p v x = ‖x - p‖ ^ (v - 1) • (x - p) := by
  simp [euclideanChart, hx]

/-- Theorem 1.1 (thm:finite-union). Translation chart for sign 1. -/
theorem euclideanChart_one (p x : Point n) : euclideanChart p 1 x = x - p := by
  simp [euclideanChart]

/-- Theorem 1.1 (thm:finite-union). Reciprocal norm for sign −1. -/
theorem euclideanChart_inv_norm {x p : Point n} (hx : x ≠ p) :
    ‖euclideanChart p (-1) x‖ = ‖x - p‖⁻¹ := by
  have hn : ‖x - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  rw [euclideanChart_off _ hx, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    show (-1 : ℝ) - 1 = -2 by norm_num, Real.rpow_neg (norm_nonneg _), Real.rpow_two]
  field_simp

/-- Theorem 1.1 (thm:finite-union). Every interior time admits a strictly later time in either
prescribed orientation. -/
theorem oriented_later (hs : s ∈ interior I) (hz : IsSign z) :
    ∃ t ∈ interior I, z * s < z * t := by
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (isOpen_interior.mem_nhds hs)
  rcases hz with rfl | rfl
  · obtain ⟨t, ht, hts⟩ := exists_between ha
    exact ⟨t, hab ⟨ht, hts.trans hb⟩, by linarith⟩
  · obtain ⟨t, ht, htb⟩ := exists_between hb
    exact ⟨t, hab ⟨ha.trans ht, htb⟩, by linarith⟩

/-- Theorem 1.1 (thm:finite-union). The oriented interior admits a cofinal sequence, whether its
supremum is finite or infinite. This encodes approach to the endpoint without endpoint values. -/
theorem oriented_sequence (hs : s ∈ interior I) (hz : IsSign z) :
    ∃ t : ℕ → ℝ, (∀ i, t i ∈ interior I) ∧
      ∀ r ∈ interior I, ∀ᶠ i in atTop, z * r < z * t i := by
  let S := (fun r ↦ z * r) '' interior I
  have hn : S.Nonempty := ⟨z * s, s, hs, rfl⟩
  by_cases hb : BddAbove S
  · obtain ⟨u, _, hu, hmem⟩ := exists_seq_tendsto_sSup hn hb
    change ∀ i, ∃ t ∈ interior I, z * t = u i at hmem
    choose t ht htu using hmem
    refine ⟨t, ht, ?_⟩
    intro r hr
    obtain ⟨p, hp, hlt⟩ := oriented_later hr hz
    have hsup := lt_csSup_of_lt hb (show z * p ∈ S from ⟨p, hp, rfl⟩) hlt
    simpa only [htu] using hu.eventually_const_lt hsup
  · have hex (i : ℕ) : ∃ t ∈ interior I, (i : ℝ) < z * t := by
      obtain ⟨_, ⟨t, ht, rfl⟩, hgt⟩ := not_bddAbove_iff.mp hb i
      exact ⟨t, ht, hgt⟩
    choose t ht hlt using hex
    refine ⟨t, ht, ?_⟩
    intro r hr
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (z * r)] with i hi
    exact hi.trans (hlt i)

/-- Theorem 1.1 (thm:finite-union). The bounded-sequence step of eq:euclidean-end. -/
theorem finite_chart_cluster (hs : s ∈ interior I) (hz : IsSign z) (θ : ℝ → Point n)
    {m : ℝ} (h : ∀ r ∈ interior I, ∃ t ∈ interior I, z * r < z * t ∧ ‖θ t‖ ≤ m + 1) :
    ∃ q : Point n, LowerLimitZero I z (fun t ↦ ‖θ t - q‖) := by
  obtain ⟨u, hu, hcof⟩ := oriented_sequence hs hz
  choose t ht hl hb using fun i ↦ h (u i) (hu i)
  have hb' (i : ℕ) : θ (t i) ∈ Metric.closedBall 0 (m + 1) := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hb i
  obtain ⟨q, _, φ, hφ, hq⟩ := (isCompact_closedBall _ _).tendsto_subseq
    (x := fun i ↦ θ (t i)) hb'
  refine ⟨q, ?_⟩
  intro δ hδ r hr
  have ho := hφ.tendsto_atTop.eventually (hcof r hr)
  have hn := hq.eventually (Metric.ball_mem_nhds q hδ)
  obtain ⟨i, hi, hi'⟩ := (ho.and hn).exists
  refine ⟨t (φ i), ht _, ?_, ?_⟩
  · rw [mul_sub]
    exact sub_pos.mpr (hi.trans (hl _))
  · simpa only [Metric.mem_ball, dist_eq_norm, Function.comp_apply] using hi'

/-- Theorem 1.1 (thm:finite-union), eq:euclidean-end. The finite-liminf case means that
some finite radius recurs on every tail. Its infimum is the lower limit. -/
theorem euclidean_end (hs : s ∈ interior I) (hz : IsSign z) (θ : ℝ → Point n) :
    ∃ p : Point n, ∃ v : ℝ, IsSign v ∧ ∃ T ∈ interior I,
      LowerLimitZero I z (fun t ↦ ‖euclideanChart p v (θ t)‖) ∧
      ∀ t ∈ interior I, 0 ≤ z * (t - T) → -v - 1 < ‖θ t - p‖ := by
  let radii : Set ℝ := {R | ∀ r ∈ interior I,
    ∃ t ∈ interior I, z * r < z * t ∧ ‖θ t‖ ≤ R}
  by_cases hfin : radii.Nonempty
  · let m := sInf radii
    obtain ⟨R, hR, hRm⟩ := exists_lt_of_csInf_lt hfin (show sInf radii < m + 1 by
      dsimp [m]; linarith)
    have hb (r : ℝ) (hr : r ∈ interior I) :
        ∃ t ∈ interior I, z * r < z * t ∧ ‖θ t‖ ≤ m + 1 := by
      obtain ⟨t, ht, hrt, hθ⟩ := hR r hr
      exact ⟨t, ht, hrt, hθ.trans hRm.le⟩
    obtain ⟨q, hq⟩ := finite_chart_cluster hs hz θ hb
    refine ⟨q, 1, Or.inr rfl, s, hs, ?_, ?_⟩
    · simpa only [euclideanChart_one] using hq
    · intro t _ _
      linarith [norm_nonneg (θ t - q)]
  · have escape (R : ℝ) : ∃ r ∈ interior I, ∀ t ∈ interior I, z * r < z * t → R < ‖θ t‖ := by
      have hn : R ∉ radii := fun h ↦ hfin ⟨R, h⟩
      change ¬∀ r ∈ interior I, ∃ t ∈ interior I, z * r < z * t ∧ ‖θ t‖ ≤ R at hn
      push Not at hn
      exact hn
    obtain ⟨u, hu, hlarge⟩ := escape 1
    obtain ⟨T, ht, hT⟩ := oriented_later hu hz
    refine ⟨0, -1, Or.inl rfl, T, ht, ?_, ?_⟩
    · intro δ hδ r hr
      obtain ⟨v, hv, hesc⟩ := escape δ⁻¹
      obtain ⟨t, hti, hrt, hvt⟩ : ∃ t ∈ interior I, z * r < z * t ∧ z * v < z * t := by
        rcases le_total (z * r) (z * v) with hle | hle
        · obtain ⟨t, ht', h⟩ := oriented_later hv hz
          exact ⟨t, ht', hle.trans_lt h, h⟩
        · obtain ⟨t, ht', h⟩ := oriented_later hr hz
          exact ⟨t, ht', h, hle.trans_lt h⟩
      have hnorm := hesc t hti hvt
      have hpos : 0 < ‖θ t‖ := (inv_pos.mpr hδ).trans hnorm
      refine ⟨t, hti, by rw [mul_sub]; exact sub_pos.mpr hrt, ?_⟩
      change ‖euclideanChart 0 (-1) (θ t)‖ < δ
      rw [euclideanChart_inv_norm (norm_pos_iff.mp hpos), sub_zero]
      exact (inv_lt_comm₀ hpos hδ).mpr hnorm
    · intro t hti hlate
      rw [mul_sub] at hlate
      rw [sub_zero]
      linarith [hlarge t hti (hT.trans_le (sub_nonneg.mp hlate))]

#print axioms euclideanChart
#print axioms euclideanChart_center
#print axioms euclideanChart_off
#print axioms euclideanChart_one
#print axioms euclideanChart_inv_norm
#print axioms oriented_later
#print axioms oriented_sequence
#print axioms finite_chart_cluster
#print axioms euclidean_end


/-- Theorem 1.1 (thm:finite-union). Equation eq:euclidean-inverse, including the totalized
denominator. -/
def euclideanQ {d : ℕ} (v : ℝ) (y : Point d) : Mat d :=
  1 + ((v - 1) / (‖y‖ ^ 2 + ({0} : Set (Point d)).indicator (fun _ ↦ (1 : ℝ)) y)) •
    Matrix.vecMulVec y.ofLp y.ofLp

/-- Theorem 1.1 (thm:finite-union). The formula for Q on the punctured chart. -/
theorem euclideanQ_off {y : Point n} (hy : y ≠ 0) (v : ℝ) :
    euclideanQ v y = 1 + ((v - 1) * ‖y‖ ^ (-2 : ℝ)) • Matrix.vecMulVec y.ofLp y.ofLp := by
  simp [euclideanQ, hy, div_eq_mul_inv, Real.rpow_neg (norm_nonneg _)]

/-- Theorem 1.1 (thm:finite-union), matrix action for Theorem 1.3 (nri:unified). -/
theorem euclideanQ_apply {y : Point n} (hy : y ≠ 0) (v : ℝ) (w : Point n) :
    Matrix.toEuclideanLin (euclideanQ v y) w =
      w + ((v - 1) * ‖y‖ ^ (-2 : ℝ) * ⟪y, w⟫) • y := by
  have hd : dotProduct y.ofLp w.ofLp = ⟪y, w⟫ := by
    rw [PiLp.inner_apply]
    simp only [dotProduct, Real.inner_apply]
  rw [euclideanQ_off hy, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, hd]
  ext i
  simp [mul_assoc, mul_comm]

/-- Theorem 1.1 (thm:finite-union). Equation eq:euclidean-metric. The identity and reflection
cases are involutions. -/
theorem euclideanQ_square {y : Point n} (hy : y ≠ 0) {v : ℝ} (hv : IsSign v) :
    euclideanQ v y * euclideanQ v y = 1 := by
  rcases hv with rfl | rfl
  · apply (reflection_identities hy (euclideanQ (-1) y) ?_).2.1
    rw [euclideanQ_off hy, show (-1 : ℝ) - 1 = -2 by norm_num, neg_mul, neg_smul,
      sub_eq_add_neg]
  · simp [euclideanQ_off hy]

/-- Theorem 1.1 (thm:finite-union). A point off the center goes to a nonzero point, and j takes it
back. -/
theorem euclideanChart_inverse {x p : Point n} (hx : x ≠ p) {v : ℝ} (hv : IsSign v) :
    euclideanChart p v x ≠ 0 ∧ p + euclideanChart 0 v (euclideanChart p v x) = x := by
  rcases hv with rfl | rfl
  · have hy : euclideanChart p (-1) x ≠ 0 := by
      apply norm_pos_iff.mp
      rw [euclideanChart_inv_norm hx]
      exact inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
    refine ⟨hy, ?_⟩
    rw [euclideanChart_off _ hy, sub_zero, euclideanChart_inv_norm hx, euclideanChart_off _ hx,
      Real.inv_rpow (norm_nonneg _), inv_smul_smul₀, add_sub_cancel]
    exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx)) _).ne'
  · simp [euclideanChart_one, sub_ne_zero.mpr hx]

/-- Theorem 1.1 (thm:finite-union). Equation eq:euclidean-metric for M = 𝓜 = Id and a = 1. -/
theorem euclidean_metric {U : Set (Point n)} {p y : Point n} {v : ℝ} (hv : IsSign v)
    (hy : y ∈ (euclideanChart p v '' (U \ {p})) ∩ Metric.ball 0 1) :
    y ≠ 0 ∧ p + euclideanChart 0 v y ∈ U ∧
      (1 : ℝ) • (euclideanQ v y * 1 * euclideanQ v y) = (euclideanQ v y) ^ 2 ∧
      (euclideanQ v y) ^ 2 = 1 := by
  obtain ⟨⟨x, ⟨hx, hxp⟩, rfl⟩, _⟩ := hy
  obtain ⟨hne, hinv⟩ := euclideanChart_inverse (show x ≠ p from hxp) hv
  refine ⟨hne, hinv.symm ▸ hx, ?_, ?_⟩
  · rw [one_smul, mul_one, sq]
  · rw [sq, euclideanQ_square hne hv]

#print axioms euclideanQ
#print axioms euclideanQ_off
#print axioms euclideanQ_apply
#print axioms euclideanQ_square
#print axioms euclideanChart_inverse
#print axioms euclidean_metric


namespace OMinimal

/-- Theorem 1.1 (thm:finite-union). The point removed from the domain of the chart is definable.
-/
theorem defSingleton (S : OMinimal) (p : Point n) : S.DefSet {p} := by
  let P := fun i : Fin n ↦ fun x : Point n ↦ x i = p i
  have h : Minimum.Test S (fun x ↦ ∀ i, P i x) := by
    apply Minimum.Test.all
    intro i
    apply (S.defSet_pos n.pos _).mpr
    simpa [P] using S.polynomial n.pos (MvPolynomial.X i) {p i} (convex_singleton _)
  have he : {x | ∀ i, P i x} = {p} := by
    ext x
    exact ⟨fun h ↦ PiLp.ext h, fun h i ↦ congrArg (fun y : Point n ↦ y i) (show x = p from h)⟩
  rw [← he]
  exact h

/-- Theorem 1.1 (thm:finite-union). The open unit ball used in eq:euclidean-metric. -/
theorem defUnitBall (S : OMinimal) (n : ℕ+) : S.DefSet (Metric.ball (0 : Point n) 1) := by
  let P : MvPolynomial (Fin n) ℝ := ∑ i, (MvPolynomial.X i)^2
  have he : {x : Point n | MvPolynomial.eval x.ofLp P ∈ Iio (1^2 : ℝ)} = Metric.ball 0 1 := by
    ext x
    rw [Metric.mem_ball, dist_zero_right, vector_norm_eq, Real.sqrt_lt' one_pos]
    simp [P, map_sum]
  rw [← he]
  exact (S.defSet_pos n.pos _).mpr (S.polynomial n.pos P _ (convex_Iio _))

/-- Theorem 1.1 (thm:finite-union). Constant maps on definable domains have definable graphs. -/
theorem defConst {m : ℕ+} (S : OMinimal) {U : Set (Point n)} (hU : S.DefSet U)
    (c : Point m) : S.DefMap U (fun _ ↦ c) := by
  have h := S.product n.pos m.pos ((S.defSet_pos n.pos _).mp hU)
    ((S.defSet_pos m.pos _).mp (S.defSingleton c))
  unfold DefMap
  rw [S.defSet_pos (Nat.add_pos_left n.pos _)]
  simpa only [Set.image2_singleton_right] using h

/-- Theorem 1.1 (thm:finite-union). The image of the punctured domain in the unit ball is
definable. In the inversion case, clear the nonzero squared norm in each coordinate. -/
theorem defChartDomain (S : OMinimal) {U : Set (Point n)} (hU : S.DefSet U)
    (p : Point n) {v : ℝ} (hv : IsSign v) :
    S.DefSet ((euclideanChart p v '' (U \ {p})) ∩ Metric.ball 0 1) := by
  let P : Fin n → MvPolynomial (Fin (n.val + n.val)) ℝ := fun i ↦
    MvPolynomial.X (i.natAdd n.val) - MvPolynomial.C (p i)
  let r : MvPolynomial (Fin (n.val + n.val)) ℝ := if v = 1 then 1 else ∑ i, (P i)^2
  let tests (i : Fin n) (w : Point (n.val + n.val)) :=
    MvPolynomial.eval w.ofLp (r * MvPolynomial.X (i.castAdd n.val) - P i) ∈ ({0} : Set ℝ)
  let T := {w | ∀ i, tests i w}
  have hn := Nat.add_pos_left n.pos n.val
  have ht : S.DefSet T := Minimum.Test.all tests (fun i ↦ (S.defSet_pos hn _).mpr
    (S.polynomial hn _ _ (convex_singleton _)))
  have htest (y x : Point n) (hx : x ≠ p) :
      concatenate y x ∈ T ↔ euclideanChart p v x = y := by
    let d := if v = 1 then (1 : ℝ) else ‖x-p‖ ^ 2
    have hr : MvPolynomial.eval (Fin.append y.ofLp x.ofLp) r = d := by
      by_cases h : v = 1
      · simp [r, d, h]
      · simp only [r, d, ite_eq_right h, P, map_sum, map_pow, map_sub, MvPolynomial.eval_X,
          MvPolynomial.eval_C, Fin.append_right]
        simp [EuclideanSpace.norm_sq_eq]
    have hd : d ≠ 0 := by
      unfold d
      split
      · exact one_ne_zero
      · exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))
    have hchart : euclideanChart p v x = d⁻¹ • (x-p) := by
      rcases hv with rfl | rfl
      · rw [euclideanChart_off _ hx, show (-1:ℝ)-1 = -2 by norm_num,
          Real.rpow_neg (norm_nonneg _), Real.rpow_two]
        norm_num [d]
      · simp [d, euclideanChart_one]
    have hcmp (i : Fin n) : tests i (concatenate y x) ↔ d * y i = x i - p i := by
      change MvPolynomial.eval (Fin.append y.ofLp x.ofLp)
        (r * MvPolynomial.X (i.castAdd n.val) - P i) = 0 ↔ _
      rw [map_sub, map_mul, hr, MvPolynomial.eval_X, Fin.append_left]
      simp only [P, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
        Fin.append_right, sub_eq_zero]
    rw [hchart, inv_smul_eq_iff₀ hd]
    constructor
    · intro h
      exact PiLp.ext fun i ↦ ((hcmp i).mp (h i)).symm
    · intro h i
      apply (hcmp i).mpr
      exact (congrArg (fun z : Point n ↦ z i) h).symm
  let A := Set.image2 concatenate (Metric.ball (0 : Point n) 1) (U \ {p})
  have ha : A ∈ S.sets _ hn := S.product n.pos n.pos
    ((S.defSet_pos n.pos _).mp (S.defUnitBall n))
    ((S.defSet_pos n.pos _).mp (S.difference hU (S.defSingleton p)))
  have hd : S.DefSet (A ∩ T) := (S.defSet_pos hn _).mpr
    (S.boolean hn ha ((S.defSet_pos hn _).mp ht)).1
  have he : fstCoord n.val n.val '' (A ∩ T) =
      (euclideanChart p v '' (U \ {p})) ∩ Metric.ball 0 1 := by
    ext y
    constructor
    · rintro ⟨w, ⟨hw, htw⟩, rfl⟩
      obtain ⟨a, ha', b, hb, rfl⟩ := Set.mem_image2.mp hw
      rw [fstCoord_concat]
      exact ⟨⟨b, hb, (htest a b hb.2).mp htw⟩, ha'⟩
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨_, ⟨mem_image2.mpr ⟨_, hy, x, hx, rfl⟩, (htest _ _ hx.2).mpr rfl⟩,
        fstCoord_concat _ _⟩
  rw [← he]
  exact S.project hd

#print axioms defSingleton
#print axioms defUnitBall
#print axioms defConst
#print axioms defChartDomain

end OMinimal


/-- Theorem 1.1 (thm:finite-union). This proves its full reduction to
Theorem 1.3 (nri:unified), which remains an explicit hypothesis. -/
theorem euclidean_of_ambient (h : AmbientIncidenceStatement) : EuclideanIncidenceStatement := by
  intro S n U ho F hc hF A hAU hA I hcv hi θ ht hθ hder
  obtain ⟨s, hs⟩ := hi
  have hU := S.domain hF
  apply assemble_sides _ s
  intro z hz
  obtain ⟨p, v, hv, T, hT, hlim, hlate⟩ := euclidean_end hs hz θ
  have hmf (t : ℝ) (ht' : t ∈ I) :
      HasDerivWithinAt θ (metricGradient (fun _ ↦ 1) F (θ t)) I t := by
    unfold metricGradient
    rw [inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one]
    exact hder t ht'
  have hmet (V : Set (Point n)) : MetricValues V (fun _ ↦ 1) :=
    fun _ _ ↦ ⟨Matrix.transpose_one.symm, Matrix.PosDef.one⟩
  have hdef (V : Set (Point n)) (hV : S.DefSet V) : S.DefMatrix V (fun _ ↦ 1) := by
    unfold OMinimal.DefMatrix
    exact S.defConst (m := ⟨n.val * n.val, Nat.mul_pos n.pos n.pos⟩) hV _
  have hlip (V : Set (Point n)) : LocallyLipschitzOn V (fun _ ↦ (1 : Mat n)) :=
    (LipschitzWith.const _).locallyLipschitz.locallyLipschitzOn
  refine h S n U ho F hc hF A hAU hA (fun _ ↦ 1) (hmet _) (hdef _ hU) (hlip _)
    I hcv 1 one_pos s hs T hT z v hz hv p θ ht hθ hmf
    (euclideanChart p v) (euclideanChart_center p v) (fun _ hx ↦ euclideanChart_off _ hx)
    (fun y ↦ p + euclideanChart 0 v y) (euclideanQ v) ?_ hlim
    (fun _ ↦ 1) (fun _ _ ↦ one_pos) ?_
    (fun _ ↦ 1) (hmet _) (hdef _ (S.defUnitBall n)) (hlip _) ?_ hlate
  · intro y w hy _
    rw [euclideanChart_off _ hy, sub_zero]
    exact ⟨rfl, euclideanQ_apply hy v w⟩
  · exact S.defConst (m := 1) (S.defChartDomain hU p hv) (singletonCoord 1)
  · intro y hy
    have hm := euclidean_metric hv hy
    exact (hm.2.2.1.trans hm.2.2.2).symm

#print axioms euclidean_of_ambient

end DefinableGradient
