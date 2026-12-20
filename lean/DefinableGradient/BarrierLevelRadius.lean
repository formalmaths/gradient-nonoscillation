module

public import DefinableGradient.QuadraticSelectSets
public import DefinableGradient.BarrierSelectScalar

/-! # A definable family of radii for the angular level estimate -/

@[expose] public section
noncomputable section
open Set WithLp
namespace DefinableGradient.Barrier
open Formula OMinimal Minimum Cover ScalarCounts
variable {S : OMinimal} {m : ℕ} {k : ℕ+} {A : Set (Point m)} {D : Set (Point (m + k.val))}
  {G : Point (m + k.val) → ℝ} {p : Point (m + k.val) → Point k} {R L : Point m → ℝ}

/-- Lemma 2.58 (nri:s2:barrier), the radii of validity of nri:s2:level-p.
The level equation and the gradient bound are cleared of their positive denominators. -/
def LevelRadius (A : Set (Point m)) (D : Set (Point (m + k.val)))
    (G : Point (m + k.val) → ℝ) (p : Point (m + k.val) → Point k)
    (R L : Point m → ℝ) (b : Point m) (a r : ℝ) : Prop :=
  b ∈ A ∧ r ∈ Ioo 0 (R b) ∧ ¬ ∃ y : Point k,
    concatenate b y ∈ D ∧ 0 < ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 < r ^ 2 ∧
    G (concatenate b y) * a = 0 - ‖y‖ ^ 2 ∧
    ‖p (concatenate b y)‖ ^ 2 * a ^ 2 < 16 * L b * ‖y‖ ^ 2

/-- Lemma 2.58 (nri:s2:barrier). Quantify over a violating normal vector,
using the restricted graphs of G and p and the exact radius R. -/
theorem level_radius_test (hR : S.DefScalar A R) (hL : S.DefScalar A L)
    (hG : S.DefScalar D G) (hp : S.DefMap D p) {n : ℕ} (hn : 0 < n)
    {b : Point n → Point m} {a r : Point n → ℝ} (hb : Tuple b) (ha : Term a) (hr : Term r) :
    Test S (fun z ↦ LevelRadius A D G p R L (b z) (a z) (r z)) := by
  let d := n + k.val
  let e := 3 + k.val
  let y := (second n k.val).lift e
  let l := second d e ((1 : Fin 3).castAdd k.val)
  let g := second d e ((2 : Fin 3).castAdd k.val)
  let q := fun z : Point (d + e) ↦ last 3 k (last d e z)
  have hq : Tuple q := fun i ↦ second d e (Fin.natAdd 3 i)
  let B := fun (z : Point n) (Y : Point k) ↦ concatenate (b z) Y
  have htest := quadratic_values (Nat.add_pos_left hn k.val) k.pos hR hL hG hp
    (hb.lift k) (second n k.val)
    (fun z v q ↦ 0 < ‖last n k z‖ ^ 2 ∧ ‖last n k z‖ ^ 2 < (r (fstCoord n k z)) ^ 2 ∧
      v 2 * a (fstCoord n k z) = 0 - ‖last n k z‖ ^ 2 ∧
      ‖q‖ ^ 2 * (a (fstCoord n k z)) ^ 2 < 16 * v 1 * ‖last n k z‖ ^ 2)
    (((Formula.const 0).lt y.sq S).conj ((y.sq.lt ((hr.lift k).lift e).sq S).conj
      (((g.mul ((ha.lift k).lift e)).eq ((Formula.const 0).sub y.sq) S).conj
        ((hq.sq.mul ((ha.lift k).lift e).sq).lt (((Formula.const 16).mul l).mul y.sq) S))))
  have hex := exists_point hn k.pos (P := fun z y ↦ b z ∈ A ∧ B z y ∈ D ∧
    0 < ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 < (r z) ^ 2 ∧ G (B z y) * a z = 0 - ‖y‖ ^ 2 ∧
    ‖p (B z y)‖ ^ 2 * (a z) ^ 2 < 16 * L (b z) * ‖y‖ ^ 2) htest
  have hrange := exists_real hn (P := fun z t ↦ (b z ∈ A ∧ t = R (b z)) ∧ r z < t)
    ((value_test (Nat.succ_pos _) hR (hb.lift 1) (second n 1 0)).conj
      ((hr.lift 1).lt (second n 1 0) S))
  apply iff_test (hrange.conj (((Formula.const 0).lt hr S).conj hex.neg))
  intro z
  constructor
  · rintro ⟨⟨_,⟨hz,rfl⟩,hlt⟩,hpos,he⟩
    exact ⟨hz,⟨hpos,hlt⟩,fun ⟨y,hy⟩ ↦ he ⟨y,hz,hy⟩⟩
  · rintro ⟨hz,hr,he⟩
    exact ⟨⟨_,⟨hz,rfl⟩,hr.2⟩,hr.1,fun ⟨y,_,hy⟩ ↦ he ⟨y,hy⟩⟩

/-- Lemma 2.58 (nri:s2:barrier), conversion between the cleared test
and the level estimate on the ball, for a positive level parameter. -/
theorem level_radius_iff {b : Point m} (hb : b ∈ A) (hball : ∀ y : Point k,
    ‖y‖ < R b → concatenate b y ∈ D) {a r : ℝ} (ha : 0 < a) :
    LevelRadius A D G p R L b a r ↔ r ∈ Ioo 0 (R b) ∧ ∀ y : Point k,
      0 < ‖y‖ → ‖y‖ < r → G (concatenate b y) = -‖y‖ ^ 2 / a →
        16 * L b * ‖y‖ ^ 2 ≤ ‖p (concatenate b y)‖ ^ 2 * a ^ 2 := by
  constructor
  · rintro ⟨_,hr,hn⟩
    refine ⟨hr,?_⟩
    intro y hy hyr hG
    apply le_of_not_gt
    have he : G (concatenate b y) * a = 0 - ‖y‖ ^ 2 := by
      simpa only [zero_sub] using (eq_div_iff ha.ne').mp hG
    exact fun hh ↦ hn ⟨y,hball y (hyr.trans hr.2),sq_pos_of_pos hy,
      (sq_lt_sq₀ hy.le hr.1.le).mpr hyr,he,hh⟩
  · rintro ⟨hr,hG⟩
    refine ⟨hb,hr,?_⟩
    rintro ⟨y,_,hy,hyr,he,hh⟩
    have hpos : 0 < ‖y‖ := (norm_nonneg _).lt_of_ne' (fun he ↦ by simp [he] at hy)
    exact hh.not_ge (hG y hpos ((sq_lt_sq₀ hpos.le hr.1.le).mp hyr)
      ((eq_div_iff ha.ne').mpr (by simpa only [zero_sub] using he)))

#print axioms level_radius_test
#print axioms level_radius_iff
end DefinableGradient.Barrier
