module

public import DefinableGradient.Blocks
public import DefinableGradient.Reference
public import DefinableGradient.Direction
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Tactic.Linarith

/-!
# Variation of state observations

Section 8 of *Non-oscillation of gradient trajectories for definable potentials*.
An ambient function on the time axis represents its restriction to the
indicated set. Names ending in `Statement` specify the assertions of this section.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.Observations
open Blocks

variable {n q : ℕ}

/-- Definition 8.3 (def:total-variation). Only values of t at indices 0 through
m are used. Any finite sample extends to such a function on the naturals. -/
def totalVariation (H : Set ℝ) (g : ℝ → Point q) : EReal :=
  sSup (insert 0 {v | ∃ m : ℕ+, ∃ t : ℕ → ℝ, (∀ i ≤ m.val, t i ∈ H) ∧
    (∀ i < m.val, t i ≤ t (i + 1)) ∧
    v = ((∑ i ∈ Finset.range m.val, ‖g (t (i + 1)) - g (t i)‖ : ℝ) : EReal)})

/-- Lemma 8.4(ii) (lem:obs-pieces). A choice of one sign per coordinate. -/
def SignedMonotone (g : ℝ → Point q) (K : Set ℝ) : Prop :=
  ∃ σ : Fin q → ℝ, (∀ i, σ i = -1 ∨ σ i = 1) ∧
    ∀ i, MonotoneOn (fun t ↦ σ i * g t i) K

/-- Lemma 8.4, inside-piece sum. A signed coordinate has range in [-B,B].
The sum of shifted coordinates lies in [0,2qB] and its increments dominate
the Euclidean increments on the piece. -/
theorem inside_sum {K : Set ℝ} {g : ℝ → Point q} {B : ℝ}
    (hb : ∀ s ∈ K, ‖g s‖ ≤ B) (hsign : SignedMonotone g K) :
    ∃ f : ℝ → ℝ, (∀ s ∈ K, 0 ≤ f s ∧ f s ≤ 2 * q * B) ∧
      ∀ s ∈ K, ∀ t ∈ K, s ≤ t → ‖g t - g s‖ ≤ f t - f s := by
  obtain ⟨σ, hσ, hmono⟩ := hsign
  let f := fun s ↦ ∑ i : Fin q, (B + σ i * g s i)
  refine ⟨f, ?_, ?_⟩
  · intro s hs
    have h (i : Fin q) : 0 ≤ B + σ i * g s i ∧ B + σ i * g s i ≤ 2 * B := by
      have hcoord := (PiLp.norm_apply_le (g s) i).trans (hb s hs)
      rw [Real.norm_eq_abs, abs_le] at hcoord
      rcases hσ i with h | h <;> rw [h] <;> constructor <;> linarith
    refine ⟨Finset.sum_nonneg fun i _ ↦ (h i).1, ?_⟩
    calc
      f s ≤ ∑ _i : Fin q, (2 * B) := Finset.sum_le_sum fun i _ ↦ (h i).2
      _ = _ := by simp; ring
  · intro s hs t ht hst
    calc
      ‖g t - g s‖ ≤ ∑ i : Fin q, ‖(g t - g s) i‖ := by
        rw [EuclideanSpace.norm_eq]
        exact (Real.sqrt_le_iff.mpr ⟨by positivity,
          Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _⟩)
      _ = f t - f s := by
        unfold f
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        have h := hmono i hs ht hst
        change σ i * g s i ≤ σ i * g t i at h
        change ‖g t i - g s i‖ = _
        rw [Real.norm_eq_abs]
        rcases hσ i with hh | hh
        · rw [hh] at h ⊢
          rw [abs_of_nonpos (by linarith)]
          ring
        · rw [hh] at h ⊢
          rw [abs_of_nonneg (by linarith)]
          ring

/-- Lemma 8.4(iii) (lem:obs-pieces). For one convex piece, telescope the
inside increments and allow 2B for the unique possible exit. Convexity rules
out reentry. -/
theorem piece_bound {K H : Set ℝ} {g : ℝ → Point q} {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ s ∈ H, ‖g s‖ ≤ B) (hk : K ⊆ H)
    (hc : Convex ℝ K) (hsign : SignedMonotone g K) :
    ∃ F : ℝ → ℝ, (∀ t, 0 ≤ F t ∧ F t ≤ 2 * (q + 1 : ℝ) * B) ∧ Monotone F ∧
      ∀ s ∈ K, ∀ t ∈ H, s ≤ t → ‖g t - g s‖ ≤ F t - F s := by
  classical
  obtain ⟨f, hf, hstep⟩ := inside_sum (fun s hs ↦ hb s (hk hs)) hsign
  let C := 2 * (q + 1 : ℝ) * B
  let F := fun t ↦ if t ∈ K then f t else if ∃ s ∈ K, s ≤ t then C else 0
  have bounds (t : ℝ) : 0 ≤ F t ∧ F t ≤ C := by
    unfold F
    split
    · rename_i ht
      exact ⟨(hf t ht).1, (hf t ht).2.trans (by unfold C; linarith)⟩
    · have hC : 0 ≤ C := by unfold C; positivity
      split <;> simp [hC]
  have step (s : ℝ) (hs : s ∈ K) (t : ℝ) (hst : s ≤ t) :
      F s ≤ F t ∧ (t ∈ H → ‖g t - g s‖ ≤ F t - F s) := by
    have he : ∃ u ∈ K, u ≤ t := ⟨s, hs, hst⟩
    by_cases ht : t ∈ K
    · simp only [F, hs, ht, ↓reduceIte]
      exact ⟨sub_nonneg.mp ((norm_nonneg _).trans (hstep _ hs _ ht hst)),
        fun _ ↦ hstep _ hs _ ht hst⟩
    · simp only [F, hs, ht, he, ↓reduceIte]
      unfold C
      constructor
      · linarith [(hf s hs).2]
      · intro ht'
        linarith [norm_sub_le (g t) (g s), hb t ht', hb s (hk hs), (hf s hs).2]
  refine ⟨F, bounds, ?_, fun s hs t ht hst ↦ (step s hs t hst).2 ht⟩
  intro s t hst
  by_cases hs : s ∈ K
  · exact (step s hs t hst).1
  by_cases he : ∃ u ∈ K, u ≤ s
  · obtain ⟨u, hu, hus⟩ := he
    have ht : t ∉ K := fun ht ↦ hs ((convex_iff_ordConnected.mp hc).out hu ht ⟨hus, hst⟩)
    have ht' : ∃ u ∈ K, u ≤ t := ⟨u, hu, hus.trans hst⟩
    simpa only [F, ht, ht', ↓reduceIte] using (bounds s).2
  · simpa only [F, hs, he, ↓reduceIte] using (bounds t).1

#print axioms totalVariation
#print axioms SignedMonotone
#print axioms inside_sum
#print axioms piece_bound

/-- Upper bound on the norm of a bounded observation on H, used in Lemma 8.4. -/
def peak (g : ℝ → Point q) (H : Set ℝ) : ℝ := sSup ((fun t ↦ ‖g t‖) '' H)

/-- Lemma 8.4(iii) (lem:obs-pieces), given the signed monotonicity on the pieces.
Summing the inside and exit contributions over pieces telescopes over any sample. -/
theorem variation_bound {H : Set ℝ} {g : ℝ → Point q} {P : Set (Set ℝ)}
    (hne : H.Nonempty) (hb : BddAbove ((fun t ↦ ‖g t‖) '' H))
    (hp : P ∈ Blocks.Part H) (hf : P.Finite)
    (hs : ∀ K ∈ P, Convex ℝ K ∧ SignedMonotone g K) :
    totalVariation H g ≤ ((2 * (q + 1 : ℝ) * P.ncard * peak g H : ℝ) : EReal) := by
  classical
  let B := peak g H
  have bound (t : ℝ) (ht : t ∈ H) : ‖g t‖ ≤ B := le_csSup hb (mem_image_of_mem _ ht)
  have hB : 0 ≤ B := by
    obtain ⟨t, ht⟩ := hne
    exact (norm_nonneg _).trans (bound t ht)
  let instP := hf.fintype
  have hpw (K : P) :=
    piece_bound hB bound ((hp.1 _ K.property).1) (hs _ K.property).1 (hs _ K.property).2
  choose F hbounds hmono hstep using hpw
  let f := fun t ↦ ∑ K : P, F K t
  have hnonneg (s : ℝ) : 0 ≤ f s :=
    Finset.sum_nonneg (fun K _ ↦ (hbounds K s).1)
  have hupper (t : ℝ) : f t ≤ 2 * (q + 1 : ℝ) * P.ncard * B := by
    calc
      f t ≤ ∑ _K : P, 2 * (q + 1 : ℝ) * B :=
        Finset.sum_le_sum fun K _ ↦ (hbounds K t).2
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
          Nat.card_coe_set_eq]
        ring
  have hdiff (s : ℝ) (hs : s ∈ H) (t : ℝ) (ht : t ∈ H) (hst : s ≤ t) :
      ‖g t - g s‖ ≤ f t - f s := by
    obtain ⟨K, hK, hsk⟩ := (hp.2 s hs).exists
    unfold f
    rw [← Finset.sum_sub_distrib]
    exact (hstep ⟨K, hK⟩ s hsk t ht hst).trans
      (Finset.single_le_sum (fun L _ ↦ sub_nonneg.mpr (hmono L hst)) (Finset.mem_univ _))
  apply sSup_le
  rintro v (rfl | ⟨m, t, ht, hle, rfl⟩)
  · have hpeak : 0 ≤ peak g H := hB
    exact_mod_cast (show 0 ≤ 2 * (q + 1 : ℝ) * P.ncard * peak g H by positivity)
  · apply EReal.coe_le_coe
    calc
      _ ≤ ∑ i ∈ Finset.range m.val, (f (t (i + 1)) - f (t i)) := by
        apply Finset.sum_le_sum
        intro i hi
        have h := Finset.mem_range.mp hi
        exact hdiff _ (ht _ h.le) _ (ht _ h) (hle i h)
      _ = f (t m.val) - f (t 0) := Finset.sum_range_sub (fun i ↦ f (t i)) _
      _ ≤ _ := (sub_le_self _ (hnonneg _)).trans (hupper _)

/-- Local absolute continuity on an interval, as in Setting 8.1 and Lemma 8.4. -/
def LocAC (x : ℝ → Point n) (I : Set ℝ) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, a ≤ b → AbsolutelyContinuousOnInterval x a b

/-- Lemma 8.4 (lem:obs-pieces). Parts (i) and (ii) require the o-minimal
decomposition and the absolute continuity argument. -/
def ObservationPiecesStatement : Prop :=
  ∀ (S : OMinimal) (n q : ℕ+) (D : Set (Point n)), S.DefSet D →
  ∀ (f : Point n → Point q) (Y : Point n → Point n), S.DefMap D f → S.DefMap D Y →
  ∀ I : Set ℝ, Convex ℝ I → (interior I).Nonempty →
  ∀ x : ℝ → Point n, LocAC x I →
  let E := I ∩ x ⁻¹' D
  let g := f ∘ x
  ∀ α : ℝ → ℝ, (∀ t ∈ I, 0 ≤ α t) →
  (∀ᵐ t : ℝ, t ∈ interior I → t ∈ E → HasDerivAt x (α t • Y (x t)) t) →
  ∃ 𝓐 ∈ Blocks.Part (univ : Set (Point n)), 𝓐.Finite ∧
    (∀ A ∈ 𝓐, S.DefSet A) ∧
    (∀ A ∈ 𝓐, ∀ K ⊆ E, Convex ℝ K → x '' K ⊆ A → SignedMonotone g K) ∧
    (∀ H ⊆ E, Convex ℝ H → ∀ P ∈ Blocks.Part H, H.Nonempty →
      (∀ K ∈ P, K ⊆ E ∧ Convex ℝ K) → P.Finite →
      BddAbove ((fun t ↦ ‖g t‖) '' H) →
      (∀ K ∈ P, ∃ A ∈ 𝓐, x '' K ⊆ A) →
      totalVariation H g ≤ ((2 * (q.val + 1 : ℝ) * P.ncard * peak g H : ℝ) : EReal))

#print axioms peak
#print axioms variation_bound
#print axioms LocAC
#print axioms ObservationPiecesStatement

/-- Corollary 8.6 (cor:obs-blocks). Statement for all reference data. -/
def BlockVariationStatement : Prop :=
  ∀ (S : OMinimal) (d : ℕ+) (J : Set ℝ) (x : ℝ → Point d)
    (Ω : Set (Point d)) (𝓕 : Set (Set ℝ)) (m : ℕ) (k : ℕ+),
    Reference S d J x Ω 𝓕 m k →
    ∀ (q : ℕ+) (V : Set (Point d)), V ⊆ Ω → S.DefSet V →
    ∀ f : Point d → Point q, Bornology.IsBounded (f '' V) → S.DefMap V f →
    ∃ D ∈ 𝓕, ∃ M : ℕ+, ∀ I, IsBlock J I → I ⊆ D ∩ (J ∩ x ⁻¹' V) →
    totalVariation I (f ∘ x) ≤
      ((2 * (q.val + 1 : ℝ) * M.val * peak (f ∘ x) I : ℝ) : EReal)

/-- Corollary 8.6 (cor:obs-blocks). The definability step for X
on definable subsets remains separate from the flow and block assertions. -/
def RestrictedFieldStatement : Prop :=
  ∀ (S : OMinimal) (d : ℕ+) L ε β M Ω F X J x,
    LocalFlow S d L ε β M Ω F X J x → ∀ V ⊆ Ω, S.DefSet V → S.DefMap V X

/-- Corollary 8.6 (cor:obs-blocks), conditional derivation. The hypotheses
are the restricted-field definability result, Lemma 8.4 and Theorem 2.22. -/
theorem block_variation_of_dependencies (hd : RestrictedFieldStatement)
    (hp : ObservationPiecesStatement) (hb : BlockAssertionStatement) :
    BlockVariationStatement := by
  intro S d J x Ω 𝓕 m k href q V hV hDef f hbounded hf
  obtain ⟨L, ε, β, M, F, X, hflow⟩ := href.1
  obtain ⟨E, γ, Q, ξ, hdata⟩ := href.2.2
  have hJ := hdata.time
  have hac : LocAC x J := by
    intro a ha b hbj hab
    apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le hab]
    exact hflow.path.mono (hJ.ordConnected.out ha hbj)
  have ha : ∀ᵐ t : ℝ, t ∈ interior J → t ∈ J ∩ x ⁻¹' V →
      HasDerivAt x ((1 : ℝ) • X (x t)) t := by
    apply Filter.Eventually.of_forall
    intro t _ ht
    rw [one_smul]
    exact hflow.flow _ ht.1
  obtain ⟨𝓐, hpart, hfin, hdef, _, hest⟩ :=
    hp S d q V hDef f X hf (hd S d L ε β M Ω F X J x hflow V hV hDef) J
      (convex_iff_ordConnected.mpr hJ.ordConnected)
      (hJ.isOpen.interior_eq.symm ▸ hJ.nonempty) x hac (fun _ ↦ 1)
      (fun _ _ ↦ zero_le_one) ha
  have hno (A : Set (Point d)) (hA : A ∈ 𝓐) : ¬UnboundedAlternation J 𝓕 x A := by
    obtain ⟨D, hD, N, hn⟩ := hb S d J x Ω 𝓕 m k href A (hdef A hA)
    intro hbad
    obtain ⟨I, hi, hsub, hc⟩ := hbad D hD (N.val + 1) (Nat.succ_pos N.val)
    have hle : N.val + 1 ≤ N.val := hn ⟨_, Nat.succ_pos _⟩ I hi hsub hc
    exact Nat.not_succ_le_self _ hle
  obtain ⟨D, hD, N, hn⟩ := block_partition d J x 𝓕 hJ 𝓐 hpart hfin hno
  refine ⟨D, hD, N, ?_⟩
  intro I hi hsub
  obtain ⟨P, hP, hPf, hPc, hK⟩ := hn I hi (hsub.trans inter_subset_left)
  have hI : I.Nonempty ∧ Convex ℝ I := by
    obtain ⟨s, _, t, _, hst, rfl⟩ := hi
    exact ⟨nonempty_Icc.mpr hst, convex_Icc _ _⟩
  have htop : BddAbove ((fun t ↦ ‖(f ∘ x) t‖) '' I) := by
    obtain ⟨C, hC⟩ := hbounded.exists_norm_le
    refine ⟨C, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hC _ (mem_image_of_mem f (hsub ht).2.2)
  have hmax : 0 ≤ peak (f ∘ x) I := by
    obtain ⟨s, hs⟩ := hI.1
    exact (norm_nonneg ((f ∘ x) s)).trans (le_csSup htop (mem_image_of_mem _ hs))
  refine (hest I (hsub.trans inter_subset_right) hI.2 P hP hI.1 ?_ hPf htop
    (fun K hk ↦ (hK K hk).2)).trans ?_
  · exact fun K hk ↦ ⟨((hP.1 K hk).1.trans hsub).trans inter_subset_right, (hK K hk).1⟩
  · apply EReal.coe_le_coe
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hPc) (by positivity)) hmax

#print axioms BlockVariationStatement
#print axioms RestrictedFieldStatement
#print axioms block_variation_of_dependencies

/-- Setting 8.1 (set:clock). Oriented interior interval. -/
def oriented (I : Set ℝ) (z : ℝ) : Set ℝ := (fun t ↦ z * t) '' interior I

/-- Setting 8.1 (set:clock). The oriented path on zJ. -/
def turn (θ : ℝ → Point n) (z r : ℝ) := θ (z * r)

/-- Setting 8.1 (set:clock). Chart domain, allowing zero only in the finite chart. -/
def chartDomain (n : ℕ) (v : ℝ) : Set (Point n) := {y | v = 1 ∨ y ≠ 0}

/-- Setting 8.1 (set:clock), equation obs-chart, on the indicated chart domain. -/
def phi (v : ℝ) (y : Point n) : Point n := ‖y‖ ^ (v - 1) • y

/-- Setting 8.1 (set:clock), matrix factor in equation obs-chart. -/
def chartQ (v : ℝ) (y : Point n) : Mat n :=
  1 + ((v - 1) * ‖y‖ ^ (v - 1)) • Matrix.vecMulVec y.ofLp y.ofLp

/-- Setting 8.1 (set:clock), admissible chart points. -/
def chartV (U : Set (Point n)) (p : Point n) (v ε : ℝ) : Set (Point n) :=
  {y ∈ chartDomain n v ∩ Metric.ball 0 ε | p + phi v y ∈ U}

/-- Setting 8.1 (set:clock), image of the admissible chart. -/
def chartD (U : Set (Point n)) (p : Point n) (v ε : ℝ) : Set (Point n) :=
  (fun y ↦ p + phi v y) '' chartV U p v ε

/-- Setting 8.1 (set:clock). A norm converges to zero at the right endpoint
exactly when this eventual estimate holds at every positive tolerance. -/
def EndZero (O : Set ℝ) (r : ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ a ∈ O, ∀ t ∈ O ∩ Ioi a, r t < δ

/-- Setting 8.1 (set:clock), zero lower limit of a nonnegative quantity. -/
def EndLowerZero (O : Set ℝ) (r : ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ a ∈ O, ∃ t ∈ O ∩ Ioi a, r t < δ

/-- Setting 8.1 (set:clock). C¹ regularity is imposed on the potential.
The clock is Lebesgue measurable and the flow equation holds almost everywhere.
All endpoint data indexed by z have constraints only for z in Z. -/
structure Clock where
  S : OMinimal
  n : ℕ+
  U : Set (Point n)
  hU : IsOpen U ∧ S.DefSet U
  F : Point n → ℝ
  hF : ContDiffOn ℝ 1 F U ∧ S.DefScalar U F
  M : Point n → Mat n
  hM : ContinuousOn M U ∧ MetricValues U M
  X : Point n → Point n
  Y : Point n → Point n
  fields : ContinuousOn X U ∧ ContinuousOn Y U ∧ ∀ w ∈ U,
    X w = -metricGradient M F w ∧ Y w = (M w).trace • X w
  I : Set ℝ
  hI : Convex ℝ I ∧ (interior I).Nonempty
  rate : ℝ → ℝ
  hrate : (∀ t ∈ interior I, 0 ≤ rate t) ∧
    AEMeasurable rate (volume.restrict (interior I))
  θ : ℝ → Point n
  hθ : MapsTo θ I U ∧ LocAC θ I
  flow : ∀ᵐ t : ℝ, t ∈ interior I → HasDerivAt θ (rate t • X (θ t)) t
  Z : Set ℝ
  hZ : Z.Nonempty ∧ ∀ z ∈ Z, IsSign z
  p : ℝ → Point n
  v : ℝ → ℝ
  T : ℝ → ℝ
  L : ℝ → ℝ
  ε : ℝ → ℝ
  β : ℝ → ℝ
  N : ℝ → Point n → Mat n
  parameters : ∀ z ∈ Z, IsSign (v z) ∧ T z ∈ oriented I z ∧
    0 < L z ∧ 0 < ε z ∧ β z ∈ Ioc (0 : ℝ) 1
  charts : ∀ z ∈ Z,
    let B := Metric.ball (0 : Point n) (ε z)
    ContinuousOn (N z) B ∧ S.DefMatrix B (N z) ∧ MetricValues B (N z) ∧
    AnnularBound (d := n) (U := B) (fun u ↦ N z u.val) 0 (L z) (ε z) (β z)
  normalize : ∀ z ∈ Z, ∀ y ∈ chartV U (p z) (v z) (ε z) \ {0},
    let Q := chartQ (v z) y
    let G := M (p z + phi (v z) y)
    (N z y).trace⁻¹ • N z y = Q * (G.trace⁻¹ • G) * Q
  admissible : ∀ z ∈ Z, ∀ t ∈ oriented I z ∩ Ioi (T z),
    turn θ z t - p z ∈ chartDomain n (v z)
  lower : ∀ z ∈ Z, EndLowerZero (oriented I z) (fun t ↦ ‖turn θ z t - p z‖ ^ v z)

/-- Setting 8.1 (set:clock), the selected sides of I relative to s. -/
def sides (C : Clock) (s : ℝ) : Set ℝ := {t ∈ C.I | ∃ z ∈ C.Z, 0 ≤ z * (t - s)}

/-- Corollary 8.2 (nri:clocks), four conclusions on an oriented end. -/
def ClocksStatement : Prop :=
  ∀ (C : Clock) (z : ℝ), z ∈ C.Z →
  let O := oriented C.I z
  let x := turn C.θ z
  let D := chartD C.U (C.p z) (C.v z) (C.ε z)
  EndZero O (fun t ↦ ‖x t - C.p z‖ ^ C.v z) ∧
  (∀ A ⊆ C.U, C.S.DefSet A → ∃ a ∈ O, ∃ e : ℕ, (e = 0 ∨ e = 1) ∧
    ∀ t ∈ O ∩ Ioi a, hit x A t = e) ∧
  (C.S.DefSet D ∧ C.S.DefMap D C.Y) ∧
  (∃ b ∈ O, x '' (O ∩ Ioi b) ⊆ D)

/-- Corollary 8.5 (nri:variation). The two global clauses additionally
assume that the physical metric is definable and locally Lipschitz. -/
def VariationStatement : Prop :=
  ∀ (C : Clock) (q : ℕ+) (Ω : Set (Point C.n)), Ω ⊆ C.U → C.S.DefSet Ω →
    ∀ f : Point C.n → Point q, C.S.DefMap Ω f →
    let E := C.I ∩ C.θ ⁻¹' Ω
    let g := f ∘ C.θ
    (∀ z ∈ C.Z, ∀ a ∈ oriented C.I z,
      let O := oriented C.I z
      let x := turn C.θ z
      O ∩ Ioi a ⊆ O ∩ x ⁻¹' Ω →
        ∃ b ∈ O ∩ Ioi a, SignedMonotone (f ∘ x) (O ∩ Ioi b)) ∧
    (∀ z ∈ C.Z, ∀ a ∈ oriented C.I z,
      let O := oriented C.I z
      let x := turn C.θ z
      O ∩ Ioi a ⊆ O ∩ x ⁻¹' Ω →
      BddAbove ((fun t ↦ ‖f (x t)‖) '' (O ∩ Ioi a)) →
        ∃ b ∈ O ∩ Ioi a, ∃ w : Point q, totalVariation (O ∩ Ioi b) (f ∘ x) < ⊤ ∧
          EndZero O (fun r ↦ ‖f (x r) - w‖)) ∧
    (∀ s ∈ interior C.I, ∀ A ⊆ C.U, C.S.DefSet A →
      C.S.DefMatrix C.U C.M → LocallyLipschitzOn C.U C.M →
      ∃ H : Set (Set ℝ), H.Finite ∧ (∀ K ∈ H, K ⊆ C.I ∧ Convex ℝ K) ∧
        (C.I ∩ C.θ ⁻¹' A) ∩ sides C s = ⋃₀ H) ∧
    (∀ s ∈ interior C.I, sides C s ⊆ E → BddAbove ((fun t ↦ ‖g t‖) '' sides C s) →
      C.S.DefMatrix C.U C.M → LocallyLipschitzOn C.U C.M → totalVariation (sides C s) g < ⊤)

#print axioms oriented
#print axioms turn
#print axioms chartDomain
#print axioms phi
#print axioms chartQ
#print axioms chartV
#print axioms chartD
#print axioms EndZero
#print axioms EndLowerZero
#print axioms Clock
#print axioms sides
#print axioms ClocksStatement
#print axioms VariationStatement

/-- Corollary 8.7 (nri:unit-tangent). Exclusive alternatives of stationarity
and convergence of both unit tangent and all the indicated secants. -/
def TangentsStatement : Prop :=
  ∀ C : Clock, C.rate '' interior C.I = {1} → ∀ z ∈ C.Z,
  let O := oriented C.I z
  let x := turn C.θ z
  let w := fun r ↦ Time.unitMap (z • C.X (x r))
  let A := {p : Point C.n | C.v z = -1 ∨ p = C.p z}
  let g := fun (p : Point C.n) (r : ℝ) ↦ Time.unitMap (C.v z • (p - x r))
  Xor (∃ a ∈ O, (x '' (O ∩ Ioi a)).ncard = 1)
    (∃ a ∈ O, ∃ e : Point C.n, ‖e‖ = 1 ∧
      (∀ r ∈ O ∩ Ioi a, deriv x r ≠ 0 ∧ w r = ‖deriv x r‖⁻¹ • deriv x r) ∧
      (totalVariation (O ∩ Ioi a) w < ⊤ ∧ EndZero O (fun r ↦ ‖w r - e‖)) ∧
      (∀ p ∈ A, ∃ b ∈ O ∩ Ioi a, p ∉ x '' (O ∩ Ioi b) ∧
        totalVariation (O ∩ Ioi b) (g p) < ⊤ ∧ EndZero O (fun r ↦ ‖g p r - e‖)))

/-- Corollary 8.8 (nri:allwidths). The right endpoint filter on the open
interval O, including the case that O is unbounded above. -/
def endFilter (O : Set ℝ) : Filter ℝ :=
  Filter.map (fun t : O ↦ t.val) Filter.atTop

/-- Corollary 8.8 (nri:allwidths). Extended-real norms permit escape.
Finiteness of the nonnegative integral is expressed using the lower integral. -/
def AllWidthsStatement : Prop :=
  ∀ (C : Clock) (z : ℝ), z ∈ C.Z → ∀ a ∈ oriented C.I z,
  ∀ (m : ℕ) (k : ℕ+) (Ω : Set (Point C.n)), Ω ⊆ C.U → C.S.DefSet Ω →
  let O := oriented C.I z ∩ Ioi a
  let x := turn C.θ z
  x '' O ⊆ Ω →
  ∀ (P : Point C.n → Point m) (N : Point C.n → Point k) (d : Point m → ℝ),
    C.S.DefMap Ω P → C.S.DefMap Ω N → C.S.DefScalar (P '' Ω) d →
    (∀ w ∈ P '' Ω, 0 < d w) →
  let u := fun r ↦ (d (P (x r)))⁻¹ • N (x r)
  let h := fun r ↦ (‖u r‖ : EReal)
  let l := Filter.liminf h (endFilter O)
  let g := fun (y : Point k) (r : ℝ) ↦ Time.unitMap (N (x r) - y)
  Filter.limsup h (endFilter O) = l ∧
  (∀ s ∈ O, l < ⊤ → ∃ b ∈ oriented C.I z ∩ Ioi s, ∃ w : Point k,
    totalVariation (oriented C.I z ∩ Ioi b) u < ⊤ ∧ EndZero O (fun r ↦ ‖u r - w‖) ∧
      (‖w‖ : EReal) = l) ∧
  EqOn (Time.unitMap ∘ u) (g 0) O ∧
  (∀ y : Point k, ∃ b ∈ O, ∃ e : Point k,
    totalVariation (oriented C.I z ∩ Ioi b) (g y) < ⊤ ∧ EndZero O (fun r ↦ ‖g y r - e‖)) ∧
  (∀ w : Point k, EndLowerZero O (fun r ↦ ‖u r - w‖) → EndZero O (fun r ↦ ‖u r - w‖)) ∧
  (∀ M : ℝ, 0 < M → ContDiffOn ℝ 1 u O → ∃ b ∈ O, ∀ t ∈ oriented C.I z ∩ Ioi b,
    (∫⁻ r in {r ∈ O | t ≤ r ∧ ‖u r‖ ≤ M}, ENNReal.ofReal ‖deriv u r‖) < ⊤)

/-- Corollary 8.8(iii) (nri:allwidths). Positive rescaling preserves
normalization, including the zero normal. -/
theorem positive_normalization (v : Point q) (a : ℝ) (ha : 0 < a) :
    Time.unitMap (a • v) = Time.unitMap v := by
  by_cases hv : v = 0
  · simp [hv]
  rw [Time.unitMap_of_ne (smul_ne_zero ha.ne' hv), Time.unitMap_of_ne hv,
    norm_smul, Real.norm_of_nonneg ha.le, smul_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ ha.ne', mul_one]

/-- Corollary 8.8(iii) (nri:allwidths), applied on the full observation domain. -/
theorem profile_normalization {m : ℕ} (O : Set ℝ) (x : ℝ → Point n)
    (Ω : Set (Point n)) (P : Point n → Point m) (N : Point n → Point q) (d : Point m → ℝ)
    (hΩ : x '' O ⊆ Ω) (hd : ∀ w ∈ P '' Ω, 0 < d w) :
    EqOn (Time.unitMap ∘ (fun r ↦ (d (P (x r)))⁻¹ • N (x r)))
      (fun r ↦ Time.unitMap (N (x r) - 0)) O := by
  intro r hr
  simp only [Function.comp_apply, sub_zero]
  exact positive_normalization _ _ (inv_pos.mpr (hd _ (mem_image_of_mem P
    (hΩ (mem_image_of_mem x hr)))))

/-- Corollary 8.8(iv) (nri:allwidths), conditional on Corollary 8.5 and
definability of the normalized observation. -/
theorem directions_of_variation (hv : VariationStatement) (C : Clock) (z : ℝ)
    (hz : z ∈ C.Z) (a : ℝ) (ha : a ∈ oriented C.I z)
    (k : ℕ+) (Ω : Set (Point C.n)) (hΩ : Ω ⊆ C.U) (hdef : C.S.DefSet Ω)
    (hx : turn C.θ z '' (oriented C.I z ∩ Ioi a) ⊆ Ω)
    (N : Point C.n → Point k) (y : Point k)
    (hj : C.S.DefMap Ω (fun w ↦ Time.unitMap (N w - y))) :
    let O := oriented C.I z ∩ Ioi a
    let g := fun r ↦ Time.unitMap (N (turn C.θ z r) - y)
    ∃ b ∈ O, ∃ e : Point k, totalVariation (oriented C.I z ∩ Ioi b) g < ⊤ ∧
      EndZero O (fun r ↦ ‖g r - e‖) := by
  let O := oriented C.I z ∩ Ioi a
  let j := fun w ↦ Time.unitMap (N w - y)
  have hs : O ⊆ oriented C.I z ∩ turn C.θ z ⁻¹' Ω :=
    fun r hr ↦ ⟨hr.1, hx (mem_image_of_mem _ hr)⟩
  have hb : BddAbove ((fun r ↦ ‖j (turn C.θ z r)‖) '' O) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨r, _, rfl⟩
    by_cases h : N (turn C.θ z r) - y = 0
    · simp [j, h, Time.unitMap]
    · exact (Time.norm_unitMap h).le
  obtain ⟨b, hb', e, hvar, hlim⟩ := (hv C k Ω hΩ hdef j hj).2.1 z hz a ha hs hb
  refine ⟨b, hb', e, hvar, ?_⟩
  intro δ hδ
  obtain ⟨c, hc, htail⟩ := hlim δ hδ
  refine ⟨max b c, ⟨?_, lt_of_lt_of_le hb'.2 (le_max_left _ _)⟩, ?_⟩
  · rcases max_choice b c with he | he
    · rw [he]
      exact hb'.1
    · rw [he]
      exact hc
  · intro r hr
    exact htail r ⟨hr.1.1, lt_of_le_of_lt (le_max_right _ _) hr.2⟩

#print axioms TangentsStatement
#print axioms endFilter
#print axioms AllWidthsStatement
#print axioms positive_normalization
#print axioms profile_normalization
#print axioms directions_of_variation

end DefinableGradient.Observations
