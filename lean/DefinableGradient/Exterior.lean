module

public import DefinableGradient.LocalEnd
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Metric extension after inversion

Lemma 7.4 (lem:exterior-decay). The extension and decay at the center.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

namespace DefinableGradient

variable {n : ℕ+} {R L β : ℝ} {M Q N : Point n → Mat n} {j : Point n → Point n}

/-- Lemma 7.4 (lem:exterior-decay). Equations eq:decay-difference and the zeroth-order part of
eq:decay-bounds. -/
theorem exterior_difference {y : Point n} (hy : y ≠ 0)
    (hj : j y = ‖y‖ ^ (-2 : ℝ) • y)
    (hq : Q y = 1 - (2 * ‖y‖ ^ (-2 : ℝ)) • Matrix.vecMulVec y.ofLp y.ofLp)
    (he : N y = Q y * M (j y) * Q y)
    (hm : ‖M (j y) - 1‖ ≤ L * ‖j y‖ ^ (-β)) :
    N y - 1 = Q y * (M (j y) - 1) * Q y ∧
      ‖N y - 1‖ = ‖M (j y) - 1‖ ∧ ‖M (j y) - 1‖ ≤ L * ‖y‖ ^ β := by
  have hinv : ‖j y‖ = ‖y‖⁻¹ := by
    have h := euclideanChart_inv_norm (p := 0) hy
    rw [euclideanChart_off _ hy, sub_zero, show (-1 : ℝ) - 1 = -2 by norm_num] at h
    rwa [hj]
  obtain ⟨_, hsq, hu⟩ := reflection_identities hy _ hq
  have hd : N y - 1 = Q y * (M (j y) - 1) * Q y := by
    rw [he, mul_sub, sub_mul, mul_one, hsq]
  refine ⟨hd, ?_, ?_⟩
  · rw [hd, CStarRing.norm_mul_mem_unitary _ hu, CStarRing.norm_mem_unitary_mul _ hu]
  · rwa [hinv, Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _), inv_inv] at hm

/-- Lemma 7.4(i) (lem:exterior-decay), continuity on the punctured ball and at zero. -/
theorem exterior_continuous (hβ : 0 < β)
    (hc : ContinuousOn M {x | R < ‖x‖})
    (hm : ∀ x, R < ‖x‖ → ‖M x - 1‖ ≤ L * ‖x‖ ^ (-β))
    (hj : MapsTo j (Metric.ball 0 R⁻¹ \ {0}) {x | R < ‖x‖})
    (hq : ∀ y ∈ Metric.ball (0 : Point n) R⁻¹ \ {0},
      j y = ‖y‖ ^ (-2 : ℝ) • y ∧
      Q y = 1 - (2 * ‖y‖ ^ (-2 : ℝ)) • Matrix.vecMulVec y.ofLp y.ofLp)
    (hn : N 0 = 1) (he : ∀ y ∈ Metric.ball (0 : Point n) R⁻¹ \ {0},
      N y = Q y * M (j y) * Q y) : ContinuousOn N (Metric.ball 0 R⁻¹) := by
  let V := Metric.ball (0 : Point n) R⁻¹ \ {0}
  have hV : IsOpen V := Metric.isOpen_ball.sdiff isClosed_singleton
  have hpow : ContinuousOn (fun y : Point n ↦ ‖y‖ ^ (-2 : ℝ)) V :=
    continuous_norm.continuousOn.rpow_const (fun _ hy ↦ Or.inl (norm_ne_zero_iff.mpr hy.2))
  have hvec : Continuous (fun y : Point n ↦ Matrix.vecMulVec y.ofLp y.ofLp) :=
    continuous_matrix (fun i k ↦
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) k))
  have hjc : ContinuousOn j V :=
    (hpow.smul continuousOn_id).congr (fun y hy ↦ (hq y hy).1)
  have hqc : ContinuousOn Q V := (continuousOn_const.sub
    ((continuousOn_const.mul hpow).smul hvec.continuousOn)).congr (fun y hy ↦ (hq y hy).2)
  have hn' : ContinuousOn N V := ((hqc.mul (hc.comp hjc hj)).mul hqc).congr he
  intro y hy
  by_cases h : y = 0
  · subst y
    have hlim : Continuous (fun x : Point n ↦ L * ‖x‖ ^ β) :=
      continuous_const.mul (continuous_norm.rpow_const (fun _ ↦ Or.inr hβ.le))
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp (hlim.continuousAt (x := 0)) ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x hx hx'
    by_cases hx0 : x = 0
    · simpa [hx0] using hε
    have hv : x ∈ V := ⟨hx, hx0⟩
    obtain ⟨_, hnorm, hbound⟩ := exterior_difference hx0 (hq x hv).1 (hq x hv).2
      (he x hv) (hm _ (hj hv))
    rw [dist_eq_norm, hn, hnorm]
    have ht := hb hx'
    simp only [norm_zero, Real.zero_rpow hβ.ne', mul_zero, dist_zero_right] at ht
    exact hbound.trans_lt ((le_abs_self _).trans_lt ht)
  · exact (hn'.continuousAt (hV.mem_nhds ⟨hy, h⟩)).continuousWithinAt

#print axioms exterior_difference
#print axioms exterior_continuous


/-- Lemma 7.4 (lem:exterior-decay). The coordinate vector used in the definition of matrix
definability. -/
def matrixVector {d : ℕ} (X : Mat d) : Point (d * d) :=
  WithLp.toLp 2 (fun i ↦ X (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

/-- Lemma 7.4(i) (lem:exterior-decay). Project the graph with polynomial equations
expressing inversion and conjugation after clearing the denominators. -/
theorem exterior_definable (S : OMinimal) (hR : 0 < R)
    (hm : S.DefMatrix {x | R < ‖x‖} M)
    (hj : MapsTo j (Metric.ball 0 R⁻¹ \ {0}) {x | R < ‖x‖})
    (hq : ∀ y ∈ Metric.ball (0 : Point n) R⁻¹ \ {0},
      j y = ‖y‖ ^ (-2 : ℝ) • y ∧
      Q y = 1 - (2 * ‖y‖ ^ (-2 : ℝ)) • Matrix.vecMulVec y.ofLp y.ofLp)
    (hn : N 0 = 1) (he : ∀ y ∈ Metric.ball (0 : Point n) R⁻¹ \ {0},
      N y = Q y * M (j y) * Q y) : S.DefMatrix (Metric.ball 0 R⁻¹) N := by
  let B := Metric.ball (0 : Point n) R⁻¹
  let V := B \ {0}
  let E := {x : Point n | R < ‖x‖}
  let m := n.val * n.val
  let d := n.val + m
  have hm' : 0 < m := Nat.mul_pos n.pos n.pos
  have hd : 0 < d := Nat.add_pos_left n.pos m
  have hd' := Nat.add_pos_left hd d
  let G := (fun x ↦ concatenate x (matrixVector (M x))) '' E
  let Y := Set.image2 concatenate V (univ : Set (Point m))
  let P := Set.image2 concatenate Y G
  have hv : S.DefSet V := S.difference (S.defBall _ (inv_pos.mpr hR)) (S.defSingleton _)
  have hu : S.DefSet (univ : Set (Point m)) := Minimum.Test.true_test S m
  have hy : Y ∈ S.sets d hd := S.product n.pos hm' ((S.defSet_pos n.pos _).mp hv)
    ((S.defSet_pos hm' _).mp hu)
  have hp : Minimum.Test S (fun w ↦ w ∈ P) := (S.defSet_pos hd' _).mpr
    (S.product hd hd hy ((S.defSet_pos hd _).mp hm))
  let y : Fin n → MvPolynomial (Fin (d + d)) ℝ :=
    fun i ↦ MvPolynomial.X ((i.castAdd m).castAdd d)
  let x : Fin n → MvPolynomial (Fin (d + d)) ℝ :=
    fun i ↦ MvPolynomial.X ((i.castAdd m).natAdd d)
  let z : Fin m → MvPolynomial (Fin (d + d)) ℝ :=
    fun i ↦ MvPolynomial.X ((i.natAdd n.val).castAdd d)
  let X : Fin n → Fin n → MvPolynomial (Fin (d + d)) ℝ :=
    fun i k ↦ MvPolynomial.X (((finProdFinEquiv (i, k)).natAdd n.val).natAdd d)
  let r := ∑ i, (y i)^2
  let q := fun i k ↦ r * MvPolynomial.C ((1 : Mat n) i k) - 2 * (y i * y k)
  let g := fun i k ↦ ∑ b, (∑ a, q i a * X a b) * q b k
  let p := fun i : Fin m ↦ r^2 * z i - g (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  let test := fun (w : Point (d + d)) ↦
    (∀ i, MvPolynomial.eval w.ofLp (r * x i - y i) = 0) ∧
    (∀ i, MvPolynomial.eval w.ofLp (p i) = 0)
  have hpoly (f : MvPolynomial (Fin (d + d)) ℝ) :
      Minimum.Test S (fun w : Point (d + d) ↦ MvPolynomial.eval w.ofLp f = 0) :=
    (S.defSet_pos hd' _).mpr (S.polynomial hd' f {0} (convex_singleton _))
  have ht : Minimum.Test S test :=
    (Minimum.Test.all _ (fun i ↦ hpoly (r * x i - y i))).conj
      (Minimum.Test.all _ (fun i ↦ hpoly (p i)))
  let A := {w ∈ P | test w}
  have ha : S.DefSet A := hp.conj ht
  have htest (u : Point n) (hu' : u ∈ V) (v : Point m) (a : Point n) :
      test (concatenate (concatenate u v) (concatenate a (matrixVector (M a)))) ↔
        a = j u ∧ v = matrixVector (N u) := by
    let w := concatenate (concatenate u v) (concatenate a (matrixVector (M a)))
    let ev := MvPolynomial.eval w.ofLp
    let s := ‖u‖ ^ 2
    have hs : s ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hu'.2)
    have ey (i) : ev (y i) = u i := by
      simp only [ev, y, w, d, m, concatenate, WithLp.ofLp_toLp,
        MvPolynomial.eval_X, Fin.append_left]
    have ex (i) : ev (x i) = a i := by
      simp only [ev, x, w, d, m, concatenate, WithLp.ofLp_toLp, MvPolynomial.eval_X,
        Fin.append_left, Fin.append_right]
    have ez (i) : ev (z i) = v i := by
      simp only [ev, z, w, d, m, concatenate, WithLp.ofLp_toLp, MvPolynomial.eval_X,
        Fin.append_left, Fin.append_right]
    have eX (i k) : ev (X i k) = M a i k := by
      simp only [ev, X, w, d, m, concatenate, matrixVector, WithLp.ofLp_toLp,
        MvPolynomial.eval_X,
        Fin.append_right, Equiv.symm_apply_apply]
    have er : ev r = s := by
      simp only [r, s, map_sum, map_pow, ey, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    have eq (i k) : ev (q i k) = (s • Q u) i k := by
      have ec (c : ℝ) : ev (MvPolynomial.C c) = c := MvPolynomial.eval_C c
      simp only [q, map_sub, map_mul, er, ec, map_ofNat, ey, (hq u hu').2,
        Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, smul_eq_mul,
        Real.rpow_neg (norm_nonneg _), Real.rpow_two]
      change s * _ - 2 * _ = s * (_ - 2 * s⁻¹ * _)
      field_simp
    have eg (i k) : ev (g i k) = s^2 * ((Q u * M a * Q u) i k) := by
      have hmx : (s • Q u) * M a * (s • Q u) = s^2 • (Q u * M a * Q u) := by
        rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, sq]
      have hmik := congrArg (fun C : Mat n ↦ C i k) hmx
      simp only [g, map_sum, map_mul, eq, eX]
      simpa only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] using hmik
    have einv : (∀ i, ev (r * x i - y i) = 0) ↔ a = j u := by
      rw [(hq u hu').1, Real.rpow_neg (norm_nonneg _), Real.rpow_two, eq_comm,
        inv_smul_eq_iff₀ hs]
      simp only [map_sub, map_mul, er, ex, ey, sub_eq_zero]
      exact ⟨fun h ↦ PiLp.ext (fun i ↦ (h i).symm), fun h i ↦
        (congrArg (fun b : Point n ↦ b i) h).symm⟩
    change ((∀ i, ev (r * x i - y i) = 0) ∧ (∀ i, ev (p i) = 0)) ↔ _
    rw [einv]
    apply and_congr_right
    intro haj
    simp only [p, map_sub, map_mul, map_pow, er, ez, eg, sub_eq_zero,
      mul_right_inj' (pow_ne_zero 2 hs), haj, ← he u hu']
    exact ⟨fun h ↦ PiLp.ext h, fun h i ↦ congrArg (fun b : Point m ↦ b i) h⟩
  let f := fun u ↦ concatenate u (matrixVector (N u))
  have him : OMinimal.fstCoord d d '' A = f '' V := by
    ext w
    constructor
    · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
      obtain ⟨b, hb, _, ⟨a, _, rfl⟩, rfl⟩ := mem_image2.mp hw
      obtain ⟨u, hu', v, _, rfl⟩ := mem_image2.mp hb
      rw [OMinimal.fstCoord_concat, ((htest u hu' v a).mp hw').2]
      exact ⟨u, hu', rfl⟩
    · rintro ⟨u, hu', rfl⟩
      exact ⟨_, ⟨mem_image2.mpr ⟨_, mem_image2.mpr ⟨u, hu', _, mem_univ _, rfl⟩,
        _, ⟨j u, hj hu', rfl⟩, rfl⟩, (htest u hu' _ _).mpr ⟨rfl, rfl⟩⟩,
        OMinimal.fstCoord_concat _ _⟩
  have hzero : S.DefSet {f 0} := by
    unfold f
    rw [hn]
    exact S.defSingleton (n := ⟨d, hd⟩) _
  have heq : f '' B = f '' V ∪ {f 0} := by
    ext b
    constructor
    · rintro ⟨u, hu', rfl⟩
      by_cases h : u = 0
      · exact Or.inr (congrArg f h)
      · exact Or.inl ⟨u, ⟨hu', h⟩, rfl⟩
    · rintro (⟨u, hu', rfl⟩ | h)
      · exact ⟨u, hu'.1, rfl⟩
      · exact ⟨0, Metric.mem_ball_self (inv_pos.mpr hR), (show b = f 0 from h).symm⟩
  change S.DefSet (f '' B)
  rw [heq, ← him, S.defSet_pos hd]
  exact (S.boolean hd ((S.defSet_pos hd _).mp (S.project ha))
    ((S.defSet_pos hd _).mp hzero)).2.1

#print axioms matrixVector
#print axioms exterior_definable


/-- Lemma 7.4(i) and (ii) (lem:exterior-decay). The conclusions on the entire ball
follow independently of the derivative estimate. -/
theorem exterior_decay_extension (S : OMinimal) (n : ℕ+) (R L β : ℝ)
    (hR : 0 < R) (_hL : 0 < L) (hβ : β ∈ Ioc (0 : ℝ) 1) :
    let E := {x : Point n | R < ‖x‖}
    ∀ M : Point n → Mat n, ContDiffOn ℝ 1 M E → S.DefMatrix E M → MetricValues E M →
    (∀ x ∈ E, ‖M x - 1‖ ≤ L * ‖x‖ ^ (-β) ∧ ‖fderiv ℝ M x‖ ≤ L * ‖x‖ ^ (-1 - β)) →
    let B := Metric.ball (0 : Point n) R⁻¹
    let V := B \ {0}
    ∀ (j : Point n → Point n) (Q : Point n → Mat n), MapsTo j V E →
    (∀ y ∈ V, j y = ‖y‖ ^ (-2 : ℝ) • y ∧
      Q y = 1 - (2 * ‖y‖ ^ (-2 : ℝ)) • Matrix.vecMulVec y.ofLp y.ofLp) →
    ∀ N : Point n → Mat n, N 0 = 1 → (∀ y ∈ V, N y = Q y * M (j y) * Q y) →
      (ContinuousOn N B ∧ S.DefMatrix B N) ∧ MetricValues B N := by
  intro E M hc hm hm' hdec B V j Q hj hq N hn he
  exact ⟨⟨exterior_continuous hβ.1 hc.continuousOn
      (fun x hx ↦ (hdec x hx).1) hj hq hn he, exterior_definable S hR hm hj hq hn he⟩,
    exterior_decay_positive hm' j Q N hj (fun y hy ↦ (hq y hy).2) hn he⟩

#print axioms exterior_decay_extension

end DefinableGradient
