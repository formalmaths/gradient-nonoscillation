module

public import DefinableGradient.NormalChart
public import DefinableGradient.FourthCoordinate
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import DefinableGradient.Rotation

/-!
# Inversion, normal frames and transfer of the reference

Lemmas 2.45–2.47. Coordinates of pairs are concatenated for Euclidean norms
and graph definability. The dimension d is m + k, including m = 0.
-/

@[expose] public section
noncomputable section
open Set WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder
namespace DefinableGradient.NormalChart
open Time

/-- Lemmas 2.45–2.47. A pair in a chart as an ambient Euclidean point. -/
def joint {m k : ℕ} (p : Point m × Point k) := concatenate p.1 p.2

/-- Lemmas 2.45–2.47. Horizontal juxtaposition of two rectangular matrices. -/
def columns {m k d : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (N : Matrix (Fin d) (Fin k) ℝ) : Matrix (Fin d) (Fin (m + k)) ℝ :=
  fun i ↦ Fin.append (A i) (N i)

/-- Lemmas 2.45 and 2.47 (eq:chart:bounds, eq:chart:data).
The second derivative of P is the derivative of its Fréchet derivative. -/
structure ChartBounds (𝓢 : OMinimal) (m : ℕ) (j k : ℕ+) (H : ℝ) (δ : Point m → ℝ)
    (U : Set (Point m)) (h : Point m → Point k)
    (N : Point m → Matrix (Fin (m + k.val)) (Fin k) ℝ)
    (P : Point m → Point (m + k.val)) (S : Point m → Mat (m + k.val))
    (Φ : Point m × Point k → Point (m + k.val)) : Prop where
  bound : 1 ≤ H
  range : ∀ u, δ u ∈ Icc 0 1
  regularH : ContDiffOn ℝ (j.val + 1 : ℕ) h U
  regularN : ContDiffOn ℝ j.val N U
  definableH : 𝓢.DefMap U h
  definableN : 𝓢.DefMap U (flatten ∘ N)
  regularP : ContDiffOn ℝ (j.val + 1 : ℕ) P U
  regularS : ContDiffOn ℝ j.val S U
  graph : ∀ u ∈ U, P u = concatenate u (h u)
  block : ∀ u ∈ U, S u = columns (jacobian P u) (N u)
  nonsingular : ∀ u ∈ U, (S u).det ≠ 0
  estimate : ∀ u ∈ U, ‖S u‖ + ‖(S u)⁻¹‖ +
    δ u * (‖fderiv ℝ (fderiv ℝ P) u‖ + ‖fderiv ℝ N u‖) ≤ H
  chart : ∀ u ∈ U, ∀ v, Φ (u, v) = P u + toEuclideanLin (N u) v

/-- Lemma 2.45 (nri:s2:inverse), all three conclusions. The inverse is
a branch on the specified tube. The proof is in ChartInverse. -/
def InverseStatement : Prop :=
  ∀ (𝓢 : OMinimal) (m : ℕ) (j k : ℕ+) (H : ℝ) δ U h N P S Φ,
  ChartBounds 𝓢 m j k H δ U h N P S Φ →
  𝓢.DefScalar univ δ → (∀ u v, |δ u - δ v| ≤ ‖u - v‖) → U = {u | 0 < δ u} →
  ∀ a τ η : ℝ, a = (8 * H^2)⁻¹ → τ = (4 * H)⁻¹ * a → η = (8 * H^2)⁻¹ * τ →
  ∀ V : Set (Point (m + k.val)), V ⊆ Set.image2 concatenate U univ →
    V = joint '' {p : Point m × Point k | p.1 ∈ U ∧ ‖p.2 - h p.1‖ < τ * δ p.1} →
    ∃ Y : Point (m + k.val) → Point m × Point k, 𝓢.DefMap V (joint ∘ Y) ∧
      ContDiffOn ℝ j.val Y V ∧ MapsTo Y V (U ×ˢ univ) ∧
      (∀ z ∈ V, Φ (Y z) = z) ∧
      (∀ u ∈ U, ∀ w : Point k, ∀ z ∈ V, z = P u + concatenate (0 : Point m) w →
        ‖joint (Y z) - concatenate u (0 : Point k)‖ ≤ 2 * H * ‖w‖ ∧
        ‖joint (Y z) - concatenate u (0 : Point k) -
          toEuclideanLin (S u)⁻¹ (concatenate (0 : Point m) w)‖ ≤
          16 * H^4 * (δ u)⁻¹ * ‖w‖^2) ∧
      ∀ u ∈ U, ∀ v : Point k, ‖v‖ < η * δ u → Φ (u, v) ∈ V ∧ Y (Φ (u, v)) = (u, v)

/-- Lemmas 2.46 and 2.47 (eq:chart:distance-function).
The singleton keeps the infimum finite even for an empty complement. -/
def cappedDistance {m : ℕ} (U : Set (Point m)) (u : Point m) : ℝ :=
  sInf ({1} ∪ (fun v ↦ ‖u - v‖) '' Uᶜ)

/-- Lemma 2.46 (nri:s2:frame), hypotheses before the choice of j. -/
structure FrameData (𝓢 : OMinimal) (m : ℕ) (k : ℕ+) (L ε : ℝ) (β : ℚ)
    (𝔹 : Set (Point (m + k.val))) (M : Point (m + k.val) → Mat (m + k.val))
    (J : Set ℝ) (𝓓 : Set (Set ℝ)) (b : ℝ → Point m)
    (h : Point m → Point k) (P : Point m → Point (m + k.val))
    (𝓤 : Set (Point m)) (M₀ : Point m → Mat (m + k.val))
    (E : Matrix (Fin (m + k.val)) (Fin k) ℝ) : Prop where
  const : 0 < L
  radius : 0 < ε
  exponent : β ∈ Ioc 0 1
  ball : 𝔹 = Metric.ball 0 ε
  continuous : ContinuousOn M 𝔹
  definable : 𝓢.DefMatrix 𝔹 M
  metric : MetricValues 𝔹 M
  annular : AnnularBound (d := dim m k) (U := 𝔹) (fun x ↦ M x.val) 0 L ε β
  time : IsTimeFilter J 𝓓
  vanishing : HasLimit 𝓓 J b 0
  complete : CompleteOpenType 𝓢 J 𝓓 J b
  definableH : 𝓢.DefMap univ h
  lipschitz : ∃ C, LipschitzWith C h
  zero : h 0 = 0
  graph : ∀ u, P u = concatenate u (h u)
  base : 𝓤 = P ⁻¹' 𝔹
  pullback : ∀ u ∈ 𝓤, M₀ u = M (P u)
  vertical : ∀ v, toEuclideanLin E v = concatenate (0 : Point m) v

/-- Lemma 2.46 (nri:s2:frame), all twelve conclusions. When m is zero E
is the canonical identification of the normal and ambient spaces.
The inverse square root is taken in the positive matrix order. -/
def FrameStatement : Prop :=
  ∀ (𝓢 : OMinimal) (m : ℕ) (k : ℕ+) (L ε : ℝ) (β : ℚ) 𝔹 M J 𝓓 b h P 𝓤 M₀ E,
  FrameData 𝓢 m k L ε β 𝔹 M J 𝓓 b h P 𝓤 M₀ E →
  ∀ j : ℕ+, 3 ≤ j.val →
  ∃ H : ℝ, 1 ≤ H ∧ ∃ U ⊆ 𝓤, IsOpen U ∧ 𝓢.DefSet U ∧
  ∃ δ : Point m → ℝ, 𝓢.DefScalar univ δ ∧ (∀ u, δ u ∈ Icc 0 1) ∧
  ∃ (NH : Point m → Matrix (Fin m) (Fin k) ℝ) (NV : Point m → Mat k)
    (N : Point m → Matrix (Fin (m + k.val)) (Fin k) ℝ),
    ContDiffOn ℝ j.val NH U ∧ ContDiffOn ℝ j.val NV U ∧
    ContDiffOn ℝ j.val N U ∧ 𝓢.DefMap U (flatten ∘ N) ∧ J ∩ b ⁻¹' U ∈ 𝓓 ∧
    (∀ u ∈ U, N u = (columns (NH u)ᵀ (NV u)ᵀ)ᵀ) ∧
    ContDiffOn ℝ (j.val + 1 : ℕ) P U ∧ ContDiffOn ℝ j.val (M ∘ P) U ∧
    (0 < m → 0 ∉ U) ∧ U = δ ⁻¹' Ioc 0 1 ∧ (∀ u, δ u = cappedDistance U u) ∧
    (∀ u ∈ U, m = 0 → P u = 0 ∧ δ u = 1 ∧ N u = CFC.sqrt (M₀ u)⁻¹ * E) ∧
    (∀ u ∈ U \ {0}, ‖fderiv ℝ (M ∘ P) u‖ ≤ H * ‖u‖ ^ ((β : ℝ) - 1)) ∧
    (∀ u ∈ U, (jacobian P u)ᵀ * M₀ u * N u = 0) ∧
    (∀ u ∈ U, (N u)ᵀ * M₀ u * N u = 1) ∧
    (∀ u ∈ U, (N u)ᵀ * M₀ u * E * (NV u - jacobian h u * NH u) = 1) ∧
    ∀ u ∈ U, ∀ (S : Mat (m + k.val)) (g : Mat m),
      S = columns (jacobian P u) (N u) → g = (jacobian P u)ᵀ * M₀ u * jacobian P u →
      S.det * g.det ≠ 0 ∧ ‖S‖ + ‖S⁻¹‖ + ‖g‖ + ‖g⁻¹‖ +
        δ u * (‖fderiv ℝ (fderiv ℝ P) u‖ + ‖fderiv ℝ N u‖) ≤ H

/-- Lemma 2.47 (nri:s2:chart), proved in ChartTransfer. The values of
B and n away from the visits to V remain existentially quantified. -/
def TransferStatement : Prop :=
  ∀ (𝓢 : OMinimal) (m : ℕ) (j k : ℕ+) (H : ℝ) (J : Set ℝ) (𝓓 : Set (Set ℝ)),
  IsTimeFilter J 𝓓 →
  ∀ U δ h N P S Φ, IsOpen U → 𝓢.DefSet U → (∀ u, δ u = cappedDistance U u) →
  ChartBounds 𝓢 m j k H δ U h N P S Φ →
  ∀ (x : ℝ → Point (m + k.val)) (b : ℝ → Point m) (w : ℝ → Point k),
  J ∩ b ⁻¹' U ∈ 𝓓 → (∀ t ∈ J, ∃ y : Point k, x t = concatenate (b t) y) →
  (∀ t ∈ J ∩ b ⁻¹' U, x t = P (b t) + concatenate (0 : Point m) (w t)) →
  CompleteOpenType 𝓢 J 𝓓 J b → Clearance 𝓢 𝓓 J b (fun t ↦ ‖w t‖) → HasLimit 𝓓 J w 0 →
  ∃ η ∈ Ioo (0 : ℝ) 1, ∃ A : Mat k, ∃ V : Set (Point (m + k.val)),
    IsOpen V ∧ 𝓢.DefSet V ∧ V ⊆ Set.image2 concatenate U univ ∧
    ∃ Y : Point (m + k.val) → Point m × Point k,
    𝓢.DefMap V (joint ∘ Y) ∧ ContDiffOn ℝ j.val Y V ∧ MapsTo Y V (U ×ˢ univ) ∧
    ∃ (B : ℝ → Point m) (n : ℝ → Point k),
    A.det ≠ 0 ∧ J ∩ x ⁻¹' V ∈ 𝓓 ∧
    (∀ z ∈ V, Φ (Y z) = z) ∧
    (∀ t ∈ J ∩ x ⁻¹' V, (B t, n t) = Y (x t)) ∧
    (∀ u ∈ U, ∀ v : Point k, ‖v‖ < η * δ u → Φ (u, v) ∈ V ∧ Y (Φ (u, v)) = (u, v)) ∧
    (∀ t ∈ J ∩ x ⁻¹' V, ‖concatenate (B t - b t) (n t)‖ ≤ 2 * H * ‖w t‖) ∧
    (∀ t ∈ J ∩ x ⁻¹' V, n t = 0 ↔ w t = 0) ∧
    (∀ D : Set (Point m), 𝓢.DefSet D → {t ∈ J | b t ∈ D ↔ B t ∈ D} ∈ 𝓓) ∧
    CompleteOpenType 𝓢 J 𝓓 J B ∧ Clearance 𝓢 𝓓 J B (fun t ↦ ‖n t‖) ∧ HasLimit 𝓓 J n 0 ∧
    (∀ ε : ℝ, 0 < ε → {t ∈ J | ‖n t - toEuclideanLin A (w t)‖ ≤ ε * ‖w t‖} ∈ 𝓓) ∧
    (∀ e : Point k, ‖e‖ = 1 → {t ∈ J | w t ≠ 0} ∈ 𝓓 →
      (HasLimit 𝓓 J (unitMap ∘ w) e ↔ HasLimit 𝓓 J (unitMap ∘ n) (unitMap (toEuclideanLin A e)))) ∧
    ∀ D ∈ 𝓓, HasLimitingDirection 𝓓 D n → HasLimitingDirection 𝓓 J w

/-- Lemma 2.45 (nri:s2:inverse), first estimate on the closed ball D_u. -/
theorem ball_subset {m k : ℕ} (δ : Point m → ℝ) (hδ : ∀ u v, |δ u - δ v| ≤ ‖u - v‖)
    (a : ℝ) (ha : a ≤ 1 / 2) (u b : Point m) (hu : 0 < δ u) (v : Point k)
    (hp : ‖concatenate b v - concatenate u (0 : Point k)‖ ≤ a * δ u) :
    0 < δ b ∧ δ u - ‖b - u‖ ≤ δ b ∧ δ u / 2 ≤ δ u - ‖b - u‖ ∧ 0 < δ u / 2 := by
  rw [Fourth.cat_sub, sub_zero] at hp
  have hd := (Fourth.norm_first _ _).trans hp
  have hl := (abs_le.mp (hδ b u)).1
  have hs := mul_le_mul_of_nonneg_right ha hu.le
  exact ⟨by linarith, by linarith, by linarith, half_pos hu⟩

/-- 2.45 (nri:s2:inverse).
Lemma 2.45 (eq:chart:unique). Starting from the contraction estimate
and the center displacement, construct the unique local solution. Here c is
(u, 0), r is aδ(u), and d is H times the displacement of z from P(u). -/
theorem chart_fixed_point {n : ℕ} (T Φ : Point n → Point n) (c z : Point n) (r d : ℝ)
    (h₀ : ‖T c - c‖ ≤ d) (hd : d < r / 4)
    (hc : ∀ p ∈ Metric.closedBall c r, ∀ q ∈ Metric.closedBall c r,
      ‖T p - T q‖ ≤ 1 / 2 * ‖p - q‖)
    (hf : ∀ p ∈ Metric.closedBall c r, T p = p ↔ Φ p = z) :
    ∃ p ∈ Metric.closedBall c r, {q ∈ Metric.closedBall c r | Φ q = z} = {p} ∧
      ‖p - c‖ ≤ 2 * d ∧ 2 * d < r / 2 := by
  let D := Metric.closedBall c r
  have hr : 0 < r := by linarith [norm_nonneg (T c - c)]
  have hcD : c ∈ D := Metric.mem_closedBall_self hr.le
  have hmap : MapsTo T D D := by
    intro p hp
    have hpc := hc p hp c hcD
    rw [Metric.mem_closedBall, dist_eq_norm] at hp ⊢
    linarith [norm_sub_le_norm_sub_add_norm_sub (T p) (T c) c]
  have hcon : ContractingWith (1 / 2) (hmap.restrict T D D) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro p q
    change dist (T p) (T q) ≤ _ * dist p.val q.val
    rw [dist_eq_norm, dist_eq_norm]
    simpa using hc p p.property q q.property
  obtain ⟨p, hp, hfix, _⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmap hcon hcD (edist_ne_top _ _)
  have he : T p = p := hfix
  refine ⟨p, hp, ?_, ?_, by linarith⟩
  · ext q
    constructor
    · rintro ⟨hq, hq'⟩
      have h := hc p hp q hq
      rw [he, (hf _ hq).mpr hq'] at h
      exact mem_singleton_iff.mpr (sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith :
        ‖p - q‖ ≤ 0))).symm
    · intro hq
      rw [mem_singleton_iff.mp hq]
      exact ⟨hp, (hf p hp).mp he⟩
  · have h := hc p hp c hcD
    rw [he] at h
    linarith [norm_sub_le_norm_sub_add_norm_sub p (T c) c]

/-- 2.46 (nri:s2:frame).
Lemma 2.46 (eq:chart:restriction). With the local graph Lipschitz bound,
restrict the given annular inequality to the graph. -/
theorem frame_restriction {𝓢 : OMinimal} {m : ℕ} {k : ℕ+} {L ε : ℝ} {β : ℚ}
    {𝔹 M J 𝓓 b h P 𝓤 M₀ E} (F : FrameData 𝓢 m k L ε β 𝔹 M J 𝓓 b h P 𝓤 M₀ E)
    (K : ℝ) (hK : 1 ≤ K) (hL : L ≤ K) (u v : Point m) (hu : u ∈ 𝓤) (hv : v ∈ 𝓤)
    (hp : ‖P u - P v‖ ≤ K * ‖u - v‖)
    (hpos : 0 < 2 * K * ‖u - v‖) (hle : 2 * K * ‖u - v‖ ≤ ‖u‖) :
    ‖M₀ u - M₀ v‖ ≤ L * ‖P u‖ ^ ((β : ℝ) - 1) * ‖P u - P v‖ ∧
    L * ‖P u‖ ^ ((β : ℝ) - 1) * ‖P u - P v‖ ≤
      K^2 * ‖u‖ ^ ((β : ℝ) - 1) * ‖u - v‖ := by
  have hnu : 0 < ‖u‖ := hpos.trans_le hle
  have hgraph : ‖u‖ ≤ ‖P u‖ := by rw [F.graph]; exact Fourth.norm_first _ _
  have hPu : P u ∈ 𝔹 := by rwa [F.base] at hu
  have hPv : P v ∈ 𝔹 := by rwa [F.base] at hv
  have hball : ‖P u‖ < ε := by simpa [F.ball, Metric.mem_ball] using hPu
  have hβ : (β : ℝ) - 1 ≤ 0 := sub_nonpos.mpr (by exact_mod_cast F.exponent.2)
  constructor
  · rw [F.pullback _ hu, F.pullback _ hv]
    have hdist : 2 * ‖P u - P v‖ ≤ ‖P u‖ := by linarith
    have ha : 0 < ‖P u - 0‖ → ‖P u - 0‖ < ε → 2 * ‖P u - P v‖ ≤ ‖P u - 0‖ →
        ‖M (P u) - M (P v)‖ ≤ L * ‖P u - 0‖ ^ ((β : ℝ) - 1) * ‖P u - P v‖ :=
      F.annular ⟨P u, hPu⟩ ⟨P v, hPv⟩
    rw [sub_zero] at ha
    exact ha (hnu.trans_le hgraph) hball hdist
  · have hpow := Real.rpow_le_rpow_of_nonpos hnu hgraph hβ
    calc
      _ ≤ K * ‖u‖ ^ ((β : ℝ) - 1) * (K * ‖u - v‖) :=
        mul_le_mul (mul_le_mul hL hpow (by positivity) (by linarith)) hp
          (norm_nonneg _) (by have := F.const; positivity)
      _ = _ := by ring

section Transfer
variable {𝓢 : OMinimal} {m k : ℕ} {J D : Set ℝ} {𝓓 : Set (Set ℝ)}
  {b B : ℝ → Point m} {w n : ℝ → Point k} {H : ℝ}

/-- 2.47 (nri:s2:chart).
Lemma 2.47(viii) (it:chart:type). Each test is decided on a filter member.
Intersecting it with the late equivalence event transfers that decision. -/
theorem chart_complete (h𝓓 : IsTimeFilter J 𝓓) (hb : CompleteOpenType 𝓢 J 𝓓 J b)
    (htest : ∀ E : Set (Point m), 𝓢.DefSet E → {t ∈ J | b t ∈ E ↔ B t ∈ E} ∈ 𝓓) :
    CompleteOpenType 𝓢 J 𝓓 J B := by
  intro E hE
  have he := htest E hE
  have neg (hn : J \ (J ∩ b ⁻¹' E) ∈ 𝓓) : J \ (J ∩ B ⁻¹' E) ∈ 𝓓 := by
    refine h𝓓.upward (h𝓓.inter he hn) ?_ sdiff_subset
    exact fun t ht ↦ ⟨ht.1.1, fun hx ↦ ht.2.2 ⟨hx.1, ht.1.2.mpr hx.2⟩⟩
  refine ⟨?_, fun h ↦ neg ((hb E hE).2 h)⟩
  rcases (hb E hE).1 with h | h
  · left
    exact h𝓓.upward (h𝓓.inter he h) (fun t ht ↦ ⟨ht.1.1, ht.1.2.mp ht.2.2⟩) inter_subset_left
  · exact Or.inr (neg h)

/-- Lemma 2.47 (eq:chart:distance). The displaced base still has at least
half the wall distance of the original one on a late set. -/
theorem chart_distance (h𝓓 : IsTimeFilter J 𝓓) (hD : D ∈ 𝓓) (hH : 1 ≤ H)
    (hc : ∀ t ∈ D, ‖concatenate (B t - b t) (n t)‖ ≤ 2 * H * ‖w t‖)
    (hw : Clearance 𝓢 𝓓 J b (fun t ↦ ‖w t‖)) (W : Set (Point m)) (hW : IsWall 𝓢 W) :
    {t ∈ J | ‖B t - b t‖ < Metric.infDist (b t) W / 2 ∧
      Metric.infDist (b t) W / 2 ≤ Metric.infDist (B t) W} ∈ 𝓓 := by
  have hp : 0 < H := by linarith
  have hsmall := hw W hW ((4 * H)⁻¹) (by positivity)
  refine h𝓓.upward (h𝓓.inter hD hsmall) ?_ (fun _ ht ↦ ht.1)
  rintro t ⟨ht, htJ, h⟩
  have hl := (Fourth.norm_first _ _).trans (hc t ht)
  have h₁ := (lt_inv_mul_iff₀ (show 0 < 4 * H by positivity)).mp h
  have h₂ := Metric.infDist_le_infDist_add_dist (x := b t) (y := B t) (s := W)
  rw [dist_comm, dist_eq_norm] at h₂
  exact ⟨htJ, by linarith, by linarith⟩

/-- 2.47 (nri:s2:chart).
Lemma 2.47(ix, x) (it:chart:clear, it:chart:limit). The comparison on the
visits transfers clearance and the zero limit to the normal coordinate. -/
theorem chart_clearance_limit (h𝓓 : IsTimeFilter J 𝓓) (hD : D ∈ 𝓓) (hH : 1 ≤ H)
    (hc : ∀ t ∈ D, ‖concatenate (B t - b t) (n t)‖ ≤ 2 * H * ‖w t‖)
    (hw : Clearance 𝓢 𝓓 J b (fun t ↦ ‖w t‖)) (hw0 : HasLimit 𝓓 J w 0) :
    Clearance 𝓢 𝓓 J B (fun t ↦ ‖n t‖) ∧ HasLimit 𝓓 J n 0 := by
  have hp : 0 < H := by linarith
  have hnorm (t : ℝ) (ht : t ∈ D) : ‖n t‖ ≤ 2 * H * ‖w t‖ := by
    refine le_trans ?_ (hc t ht)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Fourth.norm_cat]
    exact le_add_of_nonneg_left (sq_nonneg _)
  constructor
  · intro W hW ε hε
    have he := chart_distance h𝓓 hD hH hc hw W hW
    have hsmall := hw W hW (ε / (4 * H)) (by positivity)
    refine h𝓓.upward (h𝓓.inter hD (h𝓓.inter he hsmall)) ?_ (fun _ ht ↦ ht.1)
    rintro t ⟨ht, ⟨htJ, _, hd⟩, _, hs⟩
    refine ⟨htJ, (hnorm t ht).trans_lt ?_⟩
    rw [div_mul_eq_mul_div] at hs
    have h₁ := (lt_div_iff₀ (show 0 < 4 * H by positivity)).mp hs
    linarith [mul_le_mul_of_nonneg_left hd hε.le]
  · intro ε hε
    refine h𝓓.upward (h𝓓.inter hD (hw0 (ε / (2 * H)) (by positivity))) ?_ (fun _ ht ↦ ht.1)
    rintro t ⟨ht, htJ, hs⟩
    rw [sub_zero] at hs
    refine ⟨htJ, ?_⟩
    rw [sub_zero]
    exact (hnorm _ ht).trans_lt ((mul_comm _ _).trans_lt
      ((lt_div_iff₀ (by positivity)).mp hs))

/-- Lemma 2.47 (it:chart:direction-transfer), inverse on normalized directions. -/
theorem inverse_direction (A : Mat k) (hA : A.det ≠ 0) (v : Point k) (hv : ‖v‖ = 1) :
    ∃ e : Point k, ‖e‖ = 1 ∧ unitMap (toEuclideanLin A e) = v := by
  let u := toEuclideanLin A⁻¹ v
  have he : toEuclideanLin A u = v := by
    unfold u
    rw [← Rotation.act_mul, mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), Rotation.act_one]
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, norm_zero] at hv
    exact zero_ne_one hv
  have hu : u ≠ 0 := by
    intro h
    rw [h, map_zero] at he
    exact hv0 he.symm
  refine ⟨unitMap u, norm_unitMap hu, ?_⟩
  have hp : 0 < ‖u‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hu)
  rw [unitMap_of_ne hu, map_smul, he, unitMap_of_ne (smul_ne_zero hp.ne' hv0),
    norm_smul, Real.norm_of_nonneg hp.le, hv, mul_one, smul_smul, inv_mul_cancel₀ hp.ne',
    one_smul]

/-- 2.47 (nri:s2:chart).
Lemma 2.47(xiii) (it:chart:direction-transfer). Given the equivalence in
part (xii), use eventual nonvanishing and the inverse normalized direction. -/
theorem direction_transfer (h𝓓 : IsTimeFilter J 𝓓) (hD : D ∈ 𝓓)
    (hz : ∀ t ∈ D, n t = 0 ↔ w t = 0) (A : Mat k) (hA : A.det ≠ 0)
    (heq : ∀ e : Point k, ‖e‖ = 1 → {t ∈ J | w t ≠ 0} ∈ 𝓓 →
      (HasLimit 𝓓 J (unitMap ∘ w) e ↔ HasLimit 𝓓 J (unitMap ∘ n) (unitMap (toEuclideanLin A e)))) :
    ∀ E ∈ 𝓓, HasLimitingDirection 𝓓 E n → HasLimitingDirection 𝓓 J w := by
  rintro E _ ⟨v, hv, hn⟩
  obtain ⟨T, hT, _, ht⟩ := hn 1 one_pos
  have hne : {t ∈ J | w t ≠ 0} ∈ 𝓓 := by
    refine h𝓓.upward (h𝓓.inter hD hT) ?_ (fun _ ht ↦ ht.1)
    rintro t ⟨hd, h⟩
    exact ⟨h𝓓.domain hD hd, fun hw ↦ (ht t h).1 ((hz t hd).mpr hw)⟩
  have hl : HasLimit 𝓓 J (unitMap ∘ n) v := by
    intro ε hε
    obtain ⟨F, hF, _, hf⟩ := hn ε hε
    exact h𝓓.upward hF (fun t h ↦ ⟨h𝓓.domain hF h, (hf t h).2⟩) (fun _ h ↦ h.1)
  obtain ⟨e, he, hv'⟩ := inverse_direction A hA v hv
  have hw := (heq e he hne).mpr (hv' ▸ hl)
  refine ⟨e, he, ?_⟩
  intro ε hε
  have hi := h𝓓.inter hne (hw ε hε)
  exact ⟨_, hi, h𝓓.domain hi, fun _ ht ↦ ⟨ht.1.2, ht.2.2⟩⟩

end Transfer

#print axioms joint
#print axioms columns
#print axioms ChartBounds
#print axioms InverseStatement
#print axioms cappedDistance
#print axioms FrameData
#print axioms FrameStatement
#print axioms TransferStatement
#print axioms ball_subset
#print axioms chart_fixed_point
#print axioms frame_restriction
#print axioms chart_complete
#print axioms chart_distance
#print axioms chart_clearance_limit
#print axioms inverse_direction
#print axioms direction_transfer

end DefinableGradient.NormalChart
