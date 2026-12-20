module
public import DefinableGradient.ScalarCounts
public import DefinableGradient.GradientDef
public import DefinableGradient.ScalarChoice
public import DefinableGradient.Unary

/-! # One-sided velocity tests in Lemma 2.39 -/
@[expose] public section
noncomputable section
open Set WithLp Filter Topology
open scoped RealInnerProductSpace
namespace DefinableGradient.ScalarCounts
open Formula Minimum OMinimal

variable {S : OMinimal} {m k : ℕ} {U : Set (Point m)} {h : Point m → ℝ}
  {Y : Point (m + 1) → Point (m + 1)} {u : Point k → Point m} {r : Point k → ℝ}

/-- Lemma 2.39 (lem:scalar-crossing). Both indexing sets are finite. -/
theorem finite_side : Finite Side :=
  (show {τ : ℝ | τ = -1 ∨ τ = 1}.Finite from
    (Set.finite_singleton (1 : ℝ)).insert (-1)).to_subtype

theorem finite_sign : Finite SignValue :=
  (show {s : ℝ | s = -1 ∨ s = 0 ∨ s = 1}.Finite from
    ((Set.finite_singleton (1 : ℝ)).insert 0).insert (-1)).to_subtype

attribute [local instance] finite_side finite_sign

/-- Lemma 2.39 (lem:scalar-crossing). Equality of the sign of a polynomial
term to a prescribed value is a Boolean combination of polynomial tests. -/
theorem sign_test (hr : Term r) (S : OMinimal) (c : ℝ) :
    Test S (fun t ↦ Real.sign (r t) = c) := by
  have hn := (hr.lt (Formula.const 0) S).conj ((Formula.const (-1)).eq (Formula.const c) S)
  have he := (hr.eq (Formula.const 0) S).conj ((Formula.const 0).eq (Formula.const c) S)
  have hp := ((Formula.const 0).lt hr S).conj ((Formula.const 1).eq (Formula.const c) S)
  apply iff_test (hn.disj (he.disj hp))
  intro t
  rcases lt_trichotomy (r t) 0 with h | h | h
  · simp [Real.sign_of_neg h, h, h.ne, h.not_gt]
  · simp [h]
  · simp [Real.sign_of_pos h, h, h.ne', h.not_gt]

/-- Lemma 2.39 (lem:scalar-crossing). Restricted graph test for a scalar
function, including a base of dimension zero. -/
theorem value_test (hk : 0 < k) (hf : S.DefScalar U h) (hu : Tuple u) (hr : Term r) :
    Test S (fun t ↦ u t ∈ U ∧ r t = h (u t)) := by
  apply iff_test ((hu.cat hr.single).mem hk (Nat.succ_pos _) hf)
  intro t
  constructor
  · rintro ⟨x,hx,he⟩
    have h₁ := congrArg (fstCoord m 1) he
    have h₂ := congrArg (last m 1) he
    simp only [fstCoord_concat] at h₁
    simp only [last_concat] at h₂
    subst x
    exact ⟨hx, congrArg (fun v : Point 1 ↦ v 0) h₂.symm⟩
  · exact fun hh ↦ ⟨_, hh.1, by rw [hh.2]; rfl⟩

/-- Lemma 2.39 (lem:scalar-crossing). Testing the gradient in positive
dimension uses its graph. Equality is automatic in dimension zero. -/
theorem gradient_test (hk : 0 < k) (ho : IsOpen U)
    (hc : ContDiffOn ℝ 1 h U) (hf : S.DefScalar U h)
    {v : Point k → Point m} (hu : Tuple u) (hv : Tuple v) :
    Test S (fun t ↦ u t ∈ U ∧ v t = gradient h (u t)) := by
  by_cases hm : 0 < m
  · exact graph (gradient_def (n := ⟨m,hm⟩) S ho hc hf) hk hm hu hv
  obtain rfl : m = 0 := by omega
  rcases U.eq_empty_or_nonempty with rfl | hU
  · exact iff_test (Test.true_test S k).neg (by simp)
  · apply iff_test (Test.true_test S k)
    exact fun t ↦ iff_of_true trivial ⟨hU.eq_univ ▸ mem_univ _, Subsingleton.elim _ _⟩

/-- Lemma 2.39 (lem:scalar-crossing), eq:scalar-velocity. Polynomial sign
test once the field value and gradient coordinates have been supplied. -/
theorem difference_test (S : OMinimal) (τ c : ℝ)
    {w g : Point k → Point (m + 1)} (hw : Tuple w) (hg : Tuple g) :
    Test S (fun t ↦ Real.sign (τ * (height m (w t) -
      ⟪base m (g t), base m (w t)⟫)) = c) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  apply sign_test _ S
  exact (Formula.const _).mul ((hw _).sub (Term.sum
    (p := fun i : Fin m ↦ fun t ↦ w t (i.castAdd 1) * g t (i.castAdd 1))
    (fun i ↦ (hw _).mul (hg _))))

#print axioms finite_side
#print axioms finite_sign
#print axioms sign_test
#print axioms value_test
#print axioms gradient_test
#print axioms difference_test

/-- Lemma 2.39 (lem:scalar-crossing), eq:scalar-collar. Writing z = τr
parametrizes both sides by the common positive variable r. -/
def sideSign (Y : Point (m + 1) → Point (m + 1)) (h : Point m → ℝ)
    (u : Point m) (τ : Side) (r : ℝ) : SignValue :=
  ⟨Real.sign (τ.val * velocity Y h u (τ.val * r)), Real.sign_apply_eq _⟩

/-- Lemma 2.39 (lem:scalar-crossing), eq:scalar-velocity. Project out the
graph value, vector field and gradient, testing the sign of the velocity
for every polynomial substitution in the base and the side variable. -/
theorem velocity_test (hk : 0 < k) (hY : S.DefMap univ Y) (ho : IsOpen U)
    (hc : ContDiffOn ℝ 1 h U) (hf : S.DefScalar U h) (hu : Tuple u) (hr : Term r)
    (τ : Side) (c : SignValue) :
    Test S (fun t ↦ u t ∈ U ∧ sideSign Y h (u t) τ (r t) = c) := by
  have ht : Test S (fun t ↦ ∃ a : ℝ, (u t ∈ U ∧ a = h (u t)) ∧
      ∃ w : Point (m + 1), (concatenate (u t) (singletonCoord (a + τ.val * r t)) ∈ univ ∧
        w = Y (concatenate (u t) (singletonCoord (a + τ.val * r t)))) ∧
      ∃ g : Point (m + 1), (u t ∈ U ∧ base m g = gradient h (u t)) ∧
        Real.sign (τ.val * (height m w - ⟪base m g, base m w⟫)) = c.val) := by
    apply exists_real hk
    have ha := second k 1 0
    apply (value_test (Nat.succ_pos _) hf (hu.lift 1) ha).conj
    apply exists_point (Nat.succ_pos _) (Nat.succ_pos _)
    have hw := second (k + 1) (m + 1)
    have hv := (hu.lift 1).cat (ha.add ((Formula.const τ.val).mul (hr.lift 1))).single
    apply (graph hY (Nat.succ_pos _) (Nat.succ_pos _) (hv.lift (m + 1)) hw).conj
    apply exists_point (Nat.succ_pos _) (Nat.succ_pos _)
    have hg := second (k + 1 + (m + 1)) (m + 1)
    have hbase : Tuple (fun t ↦ base m (last (k + 1 + (m + 1)) (m + 1) t)) :=
      fun i ↦ hg (i.castAdd 1)
    exact (gradient_test (Nat.succ_pos _) ho hc hf
      (((hu.lift 1).lift (m + 1)).lift (m + 1)) hbase).conj
      (difference_test S τ.val c.val (hw.lift (m + 1)) hg)
  apply iff_test ht
  intro t
  constructor
  · rintro ⟨_, ⟨hU, rfl⟩, _, ⟨_, rfl⟩, g, ⟨_, hg⟩, hs⟩
    rw [hg, inner_gradient_left] at hs
    exact ⟨hU, Subtype.ext hs⟩
  · rintro ⟨hU, hsign⟩
    have hg : base m (concatenate (gradient h (u t)) (0 : Point 1)) = gradient h (u t) :=
      fstCoord_concat _ _
    refine ⟨_, ⟨hU, rfl⟩, _, ⟨mem_univ _, rfl⟩, _, ⟨hU, hg⟩, ?_⟩
    rw [hg, inner_gradient_left]
    exact congrArg Subtype.val hsign

/-- Lemma 2.39 (lem:scalar-crossing). One-variable o-minimality fixes each
velocity sign on some interval immediately to the right of zero. -/
theorem stable_velocity (hY : S.DefMap univ Y) (ho : IsOpen U)
    (hc : ContDiffOn ℝ 1 h U) (hf : S.DefScalar U h) {y : Point m} (hy : y ∈ U)
    (τ : Side) :
    ∃ c : SignValue, ∀ᶠ t in 𝓝[>] (0 : ℝ), sideSign Y h y τ t = c := by
  have hh : ∃ᶠ t in 𝓝[>] (0 : ℝ), ∃ c : SignValue, sideSign Y h y τ t = c :=
    (Eventually.of_forall (fun _ ↦ ⟨_, rfl⟩)).frequently
  obtain ⟨c, hfreq⟩ := frequently_exists.mp hh
  have hu : Tuple (fun _ : Point 1 ↦ y) := fun _ ↦ Formula.const _
  have hd := velocity_test one_pos hY ho hc hf hu (coord 0) τ c
  have hline : FiniteConvexUnion {t | y ∈ U ∧ sideSign Y h y τ t = c} :=
    S.line ((S.defSet_pos one_pos _).mp hd)
  exact ⟨c, (Unary.right_interval hline (hfreq.mono fun _ h ↦ ⟨hy, h⟩)).mono
    fun _ h ↦ h.2⟩

#print axioms sideSign
#print axioms velocity_test
#print axioms stable_velocity

end DefinableGradient.ScalarCounts
