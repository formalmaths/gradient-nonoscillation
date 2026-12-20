module

public import DefinableGradient.QuadraticSelectSets

/-! # Definability tests for the quotient and the selector fibers -/

@[expose] public section
noncomputable section
open Set WithLp Filter Topology
namespace DefinableGradient.Barrier
open OMinimal Formula Minimum Cover ScalarCounts

variable {S : OMinimal} {m k n : ℕ} {U : Set (Point m)} {D : Set (Point (m + k))}
  {width ε : Point m → ℝ} {H : Point (m + k) → ℝ} {p : Point (m + k) → Point k}

/-- Lemma 2.55 (nri:s2:quadratic), definable strict upper level test
for the punctured-ball quotient after clearing its positive denominator. -/
theorem above_test (hn : 0 < n) (hk : 0 < k) (hw : S.DefScalar U width)
    (he : S.DefScalar U ε) (hH : S.DefScalar D H) (hp : S.DefMap D p)
    (hwpos : ∀ b ∈ U, 0 < width b)
    (hball : ∀ b ∈ U, ∀ y : Point k, ‖y‖ ≤ width b → concatenate b y ∈ D)
    {b : Point n → Point m} {M : Point n → ℝ} (hb : Tuple b) (hM : Term M) :
    Test S (fun t ↦ b t ∈ U ∧ ∃ y : Point k,
      0 < ‖y‖ ∧ ‖y‖ ≤ width (b t) ∧ M t < quotient ε H p (b t) y) := by
  let a := 3 + k
  let w := second (n + k) a ((0 : Fin 3).castAdd k)
  let e := second (n + k) a ((1 : Fin 3).castAdd k)
  let h := second (n + k) a ((2 : Fin 3).castAdd k)
  have q : Tuple (fun z : Point (n + k + a) ↦ last 3 k (last (n + k) a z)) :=
    fun i ↦ second (n + k) a (Fin.natAdd 3 i)
  let t := ((second n k).lift a).sq
  have ht := quadratic_values (Nat.add_pos_left hn k) hk hw he hH hp (hb.lift k) (second n k)
    (fun z (v : Point 3) q ↦ 0 < ‖last n k z‖ ^ 2 ∧ ‖last n k z‖ ^ 2 ≤ v 0 ^ 2 ∧
      M (fstCoord n k z) * ‖last n k z‖ ^ 2 < v 2 - v 1 * ‖q‖ ^ 2)
    (((Formula.const 0).lt t S).conj ((t.le w.sq S).conj
      ((((hM.lift k).lift a).mul t).lt (h.sub (e.mul q.sq)) S)))
  apply iff_test (exists_point hn hk (P := fun z y ↦ b z ∈ U ∧ concatenate (b z) y ∈ D ∧
    0 < ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 ≤ width (b z) ^ 2 ∧
    M z * ‖y‖ ^ 2 < H (concatenate (b z) y) - ε (b z) * ‖p (concatenate (b z) y)‖ ^ 2) ht)
  intro t
  constructor
  · rintro ⟨y,hu,_,hy,hw',hq⟩
    exact ⟨hu,y,(norm_nonneg y).lt_of_ne' (fun hh ↦ by simp [hh] at hy),
      (sq_le_sq₀ (norm_nonneg _) (hwpos _ hu).le).mp hw',(lt_div_iff₀ hy).mpr hq⟩
  · rintro ⟨hu,y,hy,hw',hq⟩
    exact ⟨y,hu,hball _ hu y hw',sq_pos_of_pos hy,
      (sq_le_sq₀ (norm_nonneg _) (hwpos _ hu).le).mpr hw',(lt_div_iff₀ (sq_pos_of_pos hy)).mp hq⟩

/-- Lemma 2.55 (nri:s2:quadratic), nri:s2:bad and its interior W. -/
theorem bad_def (hk : 0 < k) (hU : S.DefSet U) (hw : S.DefScalar U width)
    (he : S.DefScalar U ε) (hH : S.DefScalar D H) (hp : S.DefMap D p)
    (hwpos : ∀ b ∈ U, 0 < width b)
    (hball : ∀ b ∈ U, ∀ y : Point k, ‖y‖ ≤ width b → concatenate b y ∈ D) :
    S.DefSet (bad U width ε H p) ∧ S.DefSet (interior (bad U width ε H p)) := by
  suffices hd : S.DefSet (bad U width ε H p) from ⟨hd,S.interior_def hd⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact S.all_zero _
  have ht := all_reals hm (P := fun b M ↦ b ∈ U ∧ ∃ y : Point k,
    0 < ‖y‖ ∧ ‖y‖ ≤ width b ∧ M < quotient ε H p b y)
    (above_test (Nat.succ_pos m) hk hw he hH hp hwpos hball (first m 1) (second m 1 0))
  exact iff_test ((show Test S (fun b ↦ b ∈ U) from hU).conj ht) fun _ ↦
    ⟨fun hh ↦ ⟨hh.1,fun M ↦ (hh.2 M).2⟩,fun hh ↦ ⟨hh.1,fun M ↦ ⟨hh.1,hh.2 M⟩⟩⟩

/-- Lemma 2.55 (nri:s2:quadratic), nri:s2:selector-set. The compact
fiber is tested by polynomial inequalities together with the scalar and
vector graphs on their actual domains. -/
theorem selector_test (hn : 0 < n) (hk : 0 < k) (hw : S.DefScalar U width)
    (he : S.DefScalar U ε) (hH : S.DefScalar D H) (hp : S.DefMap D p)
    (hwpos : ∀ b ∈ U, 0 < width b)
    (hball : ∀ b ∈ U, ∀ y : Point k, ‖y‖ ≤ width b → concatenate b y ∈ D)
    {b : Point n → Point m} {y : Point n → Point k} {s : Point n → ℝ}
    (hb : Tuple b) (hy : Tuple y) (hs : Term s) :
    Test S (fun t ↦ b t ∈ U ∧ y t ∈ selectorFiber width ε H p (b t) (s t)) := by
  let a := 3 + k
  let w := second n a ((0 : Fin 3).castAdd k)
  let e := second n a ((1 : Fin 3).castAdd k)
  let h := second n a ((2 : Fin 3).castAdd k)
  have q : Tuple (fun z : Point (n + a) ↦ last 3 k (last n a z)) :=
    fun i ↦ second n a (Fin.natAdd 3 i)
  have ht := quadratic_values hn hk hw he hH hp hb hy
    (fun z (v : Point 3) q ↦ ‖y z‖ ^ 2 ≤ v 0 ^ 2 ∧ v 2 = s z ^ 2 ∧ v 1 * ‖q‖ ^ 2 ≤ s z ^ 2)
    (((hy.lift a).sq.le w.sq S).conj ((h.eq (hs.lift a).sq S).conj
      ((e.mul q.sq).le (hs.lift a).sq S)))
  apply iff_test ht
  intro t
  constructor
  · rintro ⟨hu,_,hh,hH',hp'⟩
    exact ⟨hu,(sq_le_sq₀ (norm_nonneg _) (hwpos _ hu).le).mp hh,hH',hp'⟩
  · rintro ⟨hu,hb',hH',hp'⟩
    exact ⟨hu,hball _ hu _ hb',(sq_le_sq₀ (norm_nonneg _) (hwpos _ hu).le).mpr hb',hH',hp'⟩

#print axioms above_test
#print axioms bad_def
#print axioms selector_test

end DefinableGradient.Barrier
