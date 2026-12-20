module

public import DefinableGradient.NormalChart
public import DefinableGradient.ZeroSet
import Mathlib.Tactic.Linarith

/-! # Barrier at a zero normal -/

@[expose] public section
noncomputable section
open Set
open scoped RealInnerProductSpace
namespace DefinableGradient.Barrier
open NormalChart

/-- Lemmas 2.55 and 2.58 (nri:s2:quadratic, nri:s2:barrier).
Open domains with zero section and the potential. -/
structure Data (S : OMinimal) (m : ℕ) (k : ℕ+) (U : Set (Point m))
    (D : Set (Point (m + k.val))) (G : Point (m + k.val) → ℝ) : Prop where
  base : IsOpen U ∧ S.DefSet U
  domain : IsOpen D ∧ S.DefSet D ∧ D ⊆ image2 concatenate U univ
  section_mem : ∀ b ∈ U, concatenate b (0 : Point k) ∈ D
  potential : ContDiffOn ℝ 1 G D ∧ S.DefScalar D G
  vanishes : ∀ b ∈ U, G (concatenate b (0 : Point k)) = 0

/-- Lemmas 2.55, 2.58 and 2.59 (nri:s2:quadratic, nri:s2:barrier, nri:s2:noreturn).
Continuous definable maps into the positive half-line. -/
def Positive {m : ℕ} (S : OMinimal) (U : Set (Point m)) (f : Point m → ℝ) : Prop :=
  S.DefScalar U f ∧ ContinuousOn f U ∧ ∀ x ∈ U, 0 < f x

/-- Lemma 2.55 (nri:s2:quadratic), with derivatives computed in each factor. -/
def QuadraticStatement : Prop :=
  ∀ (S : OMinimal) (m : ℕ) (k : ℕ+) (U : Set (Point m)) D G, Data S m k U D G →
  ∀ ε, Positive S U ε → ∃ V ⊆ U, IsOpen V ∧ S.DefSet V ∧
  ∃ K δ, Positive S V K ∧ Positive S V δ ∧ dimension (U \ V) < (m : EReal) ∧
    ∀ b ∈ V, ∀ y : Point k, ‖y‖ < δ b → concatenate b y ∈ D ∧
      ‖fderiv ℝ (fun z ↦ G (concatenate z y)) b‖ ≤
        ε b * ‖gradient (fun v ↦ G (concatenate b v)) y‖ ^ 2 + K b * ‖y‖ ^ 2

/-- Lemma 2.56 (nri:s2:angular), with the angular projection applied to the gradient. -/
def AngularStatement : Prop :=
  ∀ (S : OMinimal) (k : ℕ+) (R A : ℝ), 0 < R → 0 < A →
  ∀ D : Set (Point k), D = Metric.ball 0 R →
  ∀ G : Point k → ℝ, ContDiffOn ℝ 1 G D → S.DefScalar D G →
  ∃ κ ∈ Ioc (0 : ℝ) 1, ∀ a ∈ Ioo 0 κ, ∃ δ ∈ Ioo 0 R,
  ∀ r ∈ Ioo 0 δ, ∀ ω : Point k, ‖ω‖ = 1 → G (r • ω) = -r ^ 2 / a →
    let v := gradient G (r • ω)
    A * a ^ (-2 : ℤ) ≤ ‖r⁻¹ • (v - ⟪ω, v⟫ • ω)‖ ^ 2

/-- Lemma 2.58 (nri:s2:barrier). The derivative at either end of a nontrivial
closed interval is taken from within the interval. -/
def BarrierStatement : Prop :=
  ∀ (S : OMinimal) (m : ℕ) (k : ℕ+) (U : Set (Point m)) D G, Data S m k U D G →
  ∀ V K : Point m → ℝ,
  S.DefScalar U V → ContinuousOn V U → (∀ b ∈ U, 1 ≤ V b) →
  S.DefScalar U K → ContinuousOn K U → (∀ b ∈ U, 1 ≤ K b) →
  ∃ W ⊆ U, IsOpen W ∧ S.DefSet W ∧ ∃ ρ, Positive S W ρ ∧ dimension (U \ W) < (m : EReal) ∧
  ∀ l u : ℝ, l < u → ∀ (B : ℝ → Point m) (n : ℝ → Point k),
    let I := Icc l u
    ContDiffOn ℝ 1 B I → ContDiffOn ℝ 1 n I →
    (∀ t ∈ I, concatenate (B t) (n t) ∈ D) → MapsTo B I W →
    (∀ t ∈ I, ‖n t‖ < ρ (B t) ∧ ‖derivWithin B I t‖ ≤ V (B t) ∧
      ‖derivWithin n I t + gradient (fun y ↦ G (concatenate (B t) y)) (n t)‖ ≤
        K (B t) * ‖n t‖) → Convex ℝ {t ∈ I | n t = 0}

/-- Lemma 2.59 (nri:s2:noreturn), with the preimage relative to the chart times. -/
def NoReturnStatement : Prop :=
  ∀ C : Normal, ∃ W ⊆ C.U, IsOpen W ∧ C.S.DefSet W ∧
  ∃ σ, Positive C.S W σ ∧ C.𝓙 ∩ C.B ⁻¹' W ∈ C.𝓓 ∧
  ∀ I ⊆ C.𝓙 ∩ C.B ⁻¹' W, IsCompact I → Convex ℝ I →
    (∀ t ∈ I, ‖C.n t‖ < σ (C.B t)) → Convex ℝ {t ∈ I | C.n t = 0}

/-- Lemma 2.58 (nri:s2:barrier), from equations nri:s2:cross and
nri:s2:decrease to the conclusion by Lemma 2.57. C is L(B) times q(B) squared. -/
theorem barrier_final {k : ℕ+} {l u : ℝ} (hlu : l < u)
    (n z : ℝ → Point k) (w C : ℝ → ℝ)
    (hn : ContDiffOn ℝ 1 n (Icc l u)) (hw : ContDiffOn ℝ 1 w (Icc l u))
    (hc : ContinuousOn C (Icc l u)) (hp : ∀ t ∈ Icc l u, 0 < C t)
    (hdec : ∀ t ∈ Icc l u, derivWithin w (Icc l u) t ≤
      -(1 / 8) * ‖z t‖ ^ 2 - 1 / 16 * ‖derivWithin n (Icc l u) t‖ ^ 2 + C t * ‖n t‖ ^ 2)
    (hzero : ∀ t ∈ Icc l u, n t = 0 → w t = 0)
    (hcross : ∀ t ∈ Icc l u, n t ≠ 0 → w t = 0 → 16 * C t * ‖n t‖ ^ 2 ≤ ‖z t‖ ^ 2) :
    Convex ℝ {t ∈ Icc l u | n t = 0} := by
  have hdown (t) (ht : t ∈ Icc l u) (hne : n t ≠ 0) (hz : w t = 0) :
      derivWithin w (Icc l u) t < 0 := by
    have hpos := mul_pos (hp t ht) (sq_pos_of_pos (norm_pos_iff.mpr hne))
    linarith [hdec t ht, hcross t ht hne hz, sq_nonneg ‖derivWithin n (Icc l u) t‖]
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlu.le) hc
  refine Time.connected_zero_set (k := k) (c := 1 / 16) (by norm_num) (hp s hs)
    isCompact_Icc (convex_Icc _ _) (by rw [interior_Icc]; exact nonempty_Ioo.mpr hlu)
    hn hw _ rfl ?_ (fun t ht ↦ hzero t ht.1 ht.2) ?_
  · intro t ht
    have hle := mul_le_mul_of_nonneg_right (show C t ≤ C s from hmax ht) (sq_nonneg ‖n t‖)
    linarith [hdec t ht, sq_nonneg ‖z t‖]
  · exact fun t ht ↦ hdown t ht.1 (fun he ↦ ht.2 ⟨ht.1, he⟩)

#print axioms barrier_final
end DefinableGradient.Barrier
