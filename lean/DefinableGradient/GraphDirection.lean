module

public import DefinableGradient.ObservationLimit
public import DefinableGradient.Direction
public import DefinableGradient.Quantifiers
import Mathlib.Tactic.Ring

/-!
# Limiting direction from the wall distance in Lemma 2.43

In the application, w is the map Z ∘ γ and v is the perturbed path Z ∘ x.
The wall is the closure of the image of the graph under the extension.
-/

@[expose] public section
noncomputable section
open Set

namespace DefinableGradient
open Formula Minimum OMinimal Time

/-- Lemma 2.43 (lem:graph-lower), normalize a definable observation on its
nonzero set. A unit vector lies on the graph exactly when a positive multiple
of it lies on the original graph. -/
theorem graph_unit_def {S : OMinimal} {m q : ℕ+} {E : Set (Point m)}
    {w : Point m → Point q} (hw : S.DefMap E w) :
    S.DefMap {u ∈ E | w u ≠ 0} (unitMap ∘ w) := by
  let k := m.val + q.val
  let x := fstCoord m.val q.val
  let y := last m.val q.val
  have hk : 0 < k := Nat.add_pos_left m.pos _
  let P (t : Point k) (a : ℝ) := 0 < a ∧ ‖y t‖ ^ 2 = 1 ∧ x t ∈ E ∧ a • y t = w (x t)
  have hp : Test S (fun t ↦ ∃ a, P t a) := by
    apply exists_real hk (P := P)
    have ha := second k 1 0
    have hy := (second m.val q.val).lift 1
    have hz : Tuple (fun z ↦ last k 1 z 0 • y (fstCoord k 1 z)) :=
      fun i ↦ ha.mul (hy i)
    exact ((Formula.const 0).lt ha S).conj ((hy.sq.eq (Formula.const 1) S).conj
      (Formula.graph hw (Nat.succ_pos k) m.pos ((first m.val q.val).lift 1) hz))
  apply map_of_test
  apply iff_test hp
  intro t
  change (∃ a, P t a) ↔ (x t ∈ E ∧ w (x t) ≠ 0) ∧ y t = unitMap (w (x t))
  constructor
  · rintro ⟨a, ha, hsq, he, hw'⟩
    have hy : ‖y t‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by rw [hsq, one_pow])
    have hn : ‖w (x t)‖ = a := by
      rw [← hw', norm_smul, hy, mul_one, Real.norm_of_nonneg ha.le]
    have hne := norm_pos_iff.mp (show 0 < ‖w (x t)‖ by rw [hn]; exact ha)
    refine ⟨⟨he, hne⟩, ?_⟩
    rw [unitMap_of_ne hne, hn, eq_inv_smul_iff₀ ha.ne']
    exact hw'
  · rintro ⟨⟨he, hne⟩, hy⟩
    refine ⟨‖w (x t)‖, norm_pos_iff.mpr hne, ?_, he, ?_⟩
    · rw [hy, norm_unitMap hne, one_pow]
    · rw [hy, unitMap_of_ne hne, smul_inv_smul₀ (norm_ne_zero_iff.mpr hne)]

/-- Lemma 2.43 (lem:graph-lower), the bounded normalized observation converges
to a unit vector, by Lemma 2.32 and the reverse triangle inequality. -/
theorem graph_unit_limit {S : OMinimal} {m q : ℕ+} {J : Set ℝ} {𝓓 : Set (Set ℝ)}
    (ht : IsTimeFilter J 𝓓) {E : Set (Point m)} {Q : ℝ → Point m}
    (hc : CompleteOpenType S J 𝓓 J Q) {w : Point m → Point q} (hw : S.DefMap E w)
    (hu : J ∩ Q ⁻¹' {u ∈ E | w u ≠ 0} ∈ 𝓓) :
    ∃ e : Point q, ‖e‖ = 1 ∧
      HasLimit 𝓓 (J ∩ Q ⁻¹' {u ∈ E | w u ≠ 0}) ((unitMap ∘ w) ∘ Q) e := by
  let U := {u ∈ E | w u ≠ 0}
  let f := unitMap ∘ w
  have hf : S.DefMap U f := graph_unit_def hw
  have hb : Bornology.IsBounded (f '' U) := by
    apply (Metric.isBounded_closedBall (x := (0 : Point q)) (r := 1)).subset
    rintro _ ⟨u, hu, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_unitMap hu.2).le
  obtain ⟨e, hlim⟩ := observation_limit S m q J 𝓓 ht Q hc U (S.domain hf) hu f hb hf
  refine ⟨e, ?_, hlim⟩
  by_contra hne
  have hpos := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  obtain ⟨t, ht', hsmall⟩ := ne_empty_iff_nonempty.mp
    (show {t ∈ J ∩ Q ⁻¹' U | ‖(f ∘ Q) t - e‖ < |1 - ‖e‖|} ≠ ∅ from
      fun he ↦ ht.proper (he ▸ hlim _ hpos))
  have hone : ‖(f ∘ Q) t‖ = 1 := norm_unitMap ht'.2.2
  have hlt := (abs_norm_sub_norm_le ((f ∘ Q) t) e).trans_lt hsmall
  rw [hone] at hlt
  exact (lt_irrefl _ hlt)

/-- Lemma 2.43 (eq:graph-small), the relative error estimate. -/
theorem graph_small {q : ℕ} {v w : Point q} {a d K : ℝ}
    (hK : 0 < K) (hd : 0 < d) (hdw : d ≤ K * ‖w‖) (hvw : ‖v - w‖ ≤ K * a) :
    ‖v - w‖ / ‖w‖ ≤ K ^ 2 * a / d := by
  have hw := pos_of_mul_pos_right (hd.trans_le hdw) hK.le
  apply (div_le_div_iff₀ hw hd).mpr
  calc
    _ ≤ ‖v - w‖ * (K * ‖w‖) := mul_le_mul_of_nonneg_left hdw (norm_nonneg _)
    _ ≤ K * a * (K * ‖w‖) :=
      mul_le_mul_of_nonneg_right hvw (mul_nonneg hK.le hw.le)
    _ = K ^ 2 * a * ‖w‖ := by ring

#print axioms graph_unit_def
#print axioms graph_unit_limit
#print axioms graph_small


/-- Lemma 2.43 (lem:graph-lower), the argument from the wall estimate
eq:graph-distance to the limiting direction along the original filter. -/
theorem graph_direction {S : OMinimal} {m q : ℕ+} {J : Set ℝ} {𝓓 : Set (Set ℝ)}
    (ht : IsTimeFilter J 𝓓) {E H : Set (Point m)} {Q : ℝ → Point m}
    (hq : MapsTo Q J E) (hc : CompleteOpenType S J 𝓓 J Q) (hh : IsWall S H)
    {w : Point m → Point q} (hw : S.DefMap E w) {v : ℝ → Point q} {ξ : ℝ → ℝ}
    (hcl : Clearance S 𝓓 J Q ξ) {K : ℝ} (hk : 1 ≤ K)
    (hd : ∀ u ∈ E, Metric.infDist u H ≤ K * ‖w u‖)
    (hclose : ∀ t ∈ J, ‖v t - w (Q t)‖ ≤ K * ξ t) :
    HasLimitingDirection 𝓓 J v := by
  let D := J \ (J ∩ Q ⁻¹' H)
  have hD : D ∈ 𝓓 := (hc H hh.2.2.1).2 hh.2.2.2
  have hK : 0 < K := zero_lt_one.trans_le hk
  have hdist (t : ℝ) (ht : t ∈ D) : 0 < Metric.infDist (Q t) H :=
    (hh.2.1.notMem_iff_infDist_pos hh.1).mp fun h ↦ ht.2 ⟨ht.1, h⟩
  have hpos (t : ℝ) (ht : t ∈ D) : 0 < ‖w (Q t)‖ :=
    pos_of_mul_pos_right ((hdist t ht).trans_le (hd _ (hq ht.1))) hK.le
  have hu : J ∩ Q ⁻¹' {u ∈ E | w u ≠ 0} ∈ 𝓓 := by
    exact ht.upward hD (fun t ht ↦ ⟨ht.1, hq ht.1, norm_pos_iff.mp (hpos t ht)⟩)
      inter_subset_left
  obtain ⟨e, he, hlim⟩ := graph_unit_limit ht hc hw hu
  have hne : e ≠ 0 := norm_pos_iff.mp (he.symm ▸ zero_lt_one)
  let a := fun t ↦ ‖w (Q t)‖
  apply direction_scale q e hne J 𝓓 ht D hD v a hpos
  have hdom : quotientDomain D a = D :=
    Subset.antisymm sdiff_subset fun t ht ↦ ⟨ht, (hpos t ht).ne'⟩
  rw [hdom]
  intro ε hε
  have hhalf := half_pos hε
  have hpow := pow_pos hK 2
  have hsmall := hcl H hh _ (div_pos hhalf hpow)
  refine ht.upward (ht.inter hD (ht.inter (hlim _ hhalf) hsmall)) ?_ (fun _ ht ↦ ht.1.1)
  rintro t ⟨htD, ⟨_, h₁⟩, _, h₂⟩
  refine ⟨htD, ?_⟩
  have hne' := norm_pos_iff.mp (hpos t htD)
  change ‖unitMap (w (Q t)) - e‖ < ε / 2 at h₁
  rw [unitMap_of_ne hne'] at h₁
  have hratio := graph_small hK (hdist t htD) (hd _ (hq htD.1)) (hclose t htD.1)
  have herr : ‖(a t)⁻¹ • v t - (a t)⁻¹ • w (Q t)‖ < ε / 2 := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hpos t htD)).le,
      mul_comm, ← div_eq_mul_inv]
    apply hratio.trans_lt
    rw [div_lt_iff₀ (hdist t htD)]
    have hlt := mul_lt_mul_of_pos_left h₂ hpow
    rwa [← mul_assoc, mul_div_cancel₀ _ hpow.ne'] at hlt
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add herr h₁).trans_eq (add_halves ε))

#print axioms graph_direction

end DefinableGradient
