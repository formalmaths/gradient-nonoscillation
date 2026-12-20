module

public import DefinableGradient.QuadraticRadius
public import DefinableGradient.ScalarVelocity

/-! # The bad set and the fiber for the minimum-norm selector -/

@[expose] public section
noncomputable section
open Set WithLp Filter Topology
namespace DefinableGradient.Barrier
open OMinimal Formula Minimum Cover ScalarCounts NormalChart

variable {S : OMinimal} {m k n : ℕ} {U : Set (Point m)} {D : Set (Point (m + k))}
  {width ε : Point m → ℝ} {H : Point (m + k) → ℝ} {p : Point (m + k) → Point k}

/-- Lemma 2.55 (nri:s2:quadratic), the quotient in nri:s2:bad. -/
def quotient (ε : Point m → ℝ) (H : Point (m + k) → ℝ) (p : Point (m + k) → Point k)
    (b : Point m) (y : Point k) : ℝ :=
  (H (concatenate b y) - ε b * ‖p (concatenate b y)‖ ^ 2) / ‖y‖ ^ 2

/-- Lemma 2.55 (nri:s2:quadratic), nri:s2:bad. Infinite supremum means
that every real bound is exceeded on the punctured closed ball. -/
def bad (U : Set (Point m)) (width ε : Point m → ℝ) (H : Point (m + k) → ℝ)
    (p : Point (m + k) → Point k) : Set (Point m) :=
  {b ∈ U | ∀ M : ℝ, ∃ y : Point k, 0 < ‖y‖ ∧ ‖y‖ ≤ width b ∧ M < quotient ε H p b y}

/-- Lemma 2.55 (nri:s2:quadratic), nri:s2:selector-set. -/
def selectorFiber (width ε : Point m → ℝ) (H : Point (m + k) → ℝ)
    (p : Point (m + k) → Point k) (b : Point m) (s : ℝ) : Set (Point k) :=
  {y | ‖y‖ ≤ width b ∧ H (concatenate b y) = s ^ 2 ∧ ε b * ‖p (concatenate b y)‖ ^ 2 ≤ s ^ 2}

/-- Lemma 2.55 (nri:s2:quadratic), domain of the selector. -/
def selectorDomain (W : Set (Point m)) (width ε : Point m → ℝ) (H : Point (m + k) → ℝ)
    (p : Point (m + k) → Point k) : Set (Point (m + 1)) :=
  {z | fstCoord m 1 z ∈ W ∧ 0 < last m 1 z 0 ∧
    (selectorFiber width ε H p (fstCoord m 1 z) (last m 1 z 0)).Nonempty}

/-- Lemma 2.55 (nri:s2:quadratic), substitute the definable values of
the two scalar base functions and the two fields into a first-order test. -/
theorem quadratic_values (hn : 0 < n) (hk : 0 < k) (hw : S.DefScalar U width)
    (he : S.DefScalar U ε) (hH : S.DefScalar D H) (hp : S.DefMap D p)
    {b : Point n → Point m} {y : Point n → Point k} (hb : Tuple b) (hy : Tuple y)
    (R : Point n → Point 3 → Point k → Prop)
    (hR : Test S (fun z : Point (n + (3 + k)) ↦
      R (fstCoord n _ z) (fstCoord 3 k (last n _ z)) (last 3 k (last n _ z)))) :
    Test S (fun z ↦ b z ∈ U ∧ concatenate (b z) (y z) ∈ D ∧
      R z (toLp 2 ![width (b z), ε (b z), H (concatenate (b z) (y z))])
        (p (concatenate (b z) (y z)))) := by
  let a := 3 + k
  let v := fun i : Fin 3 ↦ second n a (i.castAdd k)
  let q := fun i : Fin k ↦ second n a (Fin.natAdd 3 i)
  have h₁ := value_test (Nat.add_pos_left hn a) hw (hb.lift a) (v 0)
  have h₂ := value_test (Nat.add_pos_left hn a) he (hb.lift a) (v 1)
  have h₃ := value_test (Nat.add_pos_left hn a) hH ((hb.cat hy).lift a) (v 2)
  have h₄ := graph hp (Nat.add_pos_left hn a) (Nat.add_pos_right m hk) ((hb.cat hy).lift a)
    (y := fun z ↦ last 3 k (last n a z)) q
  have h := exists_point hn (Nat.add_pos_right 3 hk)
    (P := fun t u ↦ (b t ∈ U ∧ fstCoord 3 k u 0 = width (b t)) ∧
      (b t ∈ U ∧ fstCoord 3 k u 1 = ε (b t)) ∧
      (concatenate (b t) (y t) ∈ D ∧ fstCoord 3 k u 2 = H (concatenate (b t) (y t))) ∧
      (concatenate (b t) (y t) ∈ D ∧ last 3 k u = p (concatenate (b t) (y t))) ∧
      R t (fstCoord 3 k u) (last 3 k u))
    (h₁.conj (h₂.conj (h₃.conj (h₄.conj hR))))
  apply iff_test h
  intro z
  constructor
  · rintro ⟨u,⟨hb,hw'⟩,⟨_,he'⟩,⟨hd,hH'⟩,⟨_,hp'⟩,hr⟩
    have ht : fstCoord 3 k u = toLp 2 ![width (b z),ε (b z),H (concatenate (b z) (y z))] := by
      apply PiLp.ext
      intro i
      fin_cases i <;> assumption
    exact ⟨hb,hd,ht ▸ hp' ▸ hr⟩
  · rintro ⟨hb,hd,hr⟩
    refine ⟨concatenate (toLp 2 ![width (b z),ε (b z),H (concatenate (b z) (y z))])
      (p (concatenate (b z) (y z))),?_⟩
    simp only [fstCoord_concat,last_concat]
    exact ⟨⟨hb,rfl⟩,⟨hb,rfl⟩,⟨hd,rfl⟩,⟨hd,trivial⟩,hr⟩

#print axioms quotient
#print axioms bad
#print axioms selectorFiber
#print axioms selectorDomain
#print axioms quadratic_values

end DefinableGradient.Barrier
