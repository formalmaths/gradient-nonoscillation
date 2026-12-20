module

public import DefinableGradient.Bands
public import DefinableGradient.Lift
public import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! # Controls, comparison metrics and energy tests on a cap -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace DefinableGradient.Bands
open Polar

/-- Lemma 5.8 (lem:cap-controls). The bound on a maximum is written
componentwise for θ and every coordinate of j. -/
def ControlsStatement : Prop :=
  ∀ (B : Sections) (ζ : ℝ), 0 < ζ →
  ∃ U ∈ B.C.polarFamily, IsOpen U ∧ U ⊆ B.O ∧
  ∃ (n : ℕ+) (j : Point (B.C.m + 1) → Point n),
    Packet (m := ⟨B.C.m + 1, Nat.succ_pos _⟩) (p := n) B.C.S U j ∧
  ∀ W ⊆ B.C.U, IsOpen W →
  ∀ a : Point B.C.m → ℝ, ContDiffOn ℝ 1 a W → (∀ b ∈ W, 0 < a b) →
  let O := Lift.cylinder W (Ioi 0)
  ∀ (u θ : Point (B.C.m + 1) → ℝ) (L : Point (B.C.m + 1) → Mat (B.C.m + 1)),
  ContDiffOn ℝ 1 u O → ContDiffOn ℝ 1 θ O → ContinuousOn L O →
  ∀ y ∈ U ∩ O, ∀ s ∈ Ioo 0 B.radius, ∀ v : Point (B.C.m + 1),
    u y ∈ Icc (3 / 5 : ℝ) (9 / 10) →
    (∀ w ∈ O, u w = (a (Lift.base w))⁻¹ * Lift.last w) →
    (∀ w ∈ O, θ w = (Real.sqrt (1 + u w ^ 2))⁻¹ * u w) →
    (∀ b, let K := 16 * Real.sqrt (B.C.m + 1 : ℝ) * ‖Matrix.toEuclideanLin (L y) b‖
          B.L.a y * |fderiv ℝ θ y b| ≤ K ∧
          ∀ i, B.L.a y * |fderiv ℝ (fun z ↦ j z i) y b| ≤ K) →
    let t := B.L.a y
    let l := ‖Matrix.toEuclideanLin (L y) v‖
    let r := min (ζ * ‖v‖) (B.K₁ * l)
    t * B.Γ y s v ≤ r ∧ t * |fderiv ℝ u y v| ≤ B.K₁ * l ∧
    (∀ z ∈ B.dirs y, ∀ w ∈ B.dirs y, B.L.f (y, z) = B.L.f (y,w) →
      t * |⟪B.vec y z - B.vec y w, Matrix.toEuclideanLin (B.L.gbar y) v⟫| ≤
        B.C.H⁻¹ * (‖B.L.p (y, z)‖ + ‖B.L.p (y,w)‖) * r) ∧
    ∀ z ∈ B.cap ∩ B.dirs y, B.L.f (y, z) = B.F (y, s) →
      let p := ‖B.L.p (y, z)‖ + ‖B.P (y, s)‖
      t * ‖B.vec y z - B.V (y, s)‖ ≤ B.K₁ * ζ * p ∧
      t * |⟪B.vec y z - B.V (y, s), Matrix.toEuclideanLin (B.L.gbar y) v⟫| ≤ B.K₁ * p * l

/-- Setting 5.11 (set:cap-comparison). Directional covariant derivative
of a row in the product metric, using the Christoffel correction of 4.12. -/
def dualRow {n : ℕ} (g L : Point n → Mat n) (j : Fin n) (y v w : Point n) :=
  fderiv ℝ (fun x ↦ Lift.row L j x v) y w - Lift.row L j y (Lift.correction g y w v)

/-- Setting 5.11 (set:cap-comparison). All the inequalities on the testing
region are assumptions of this setting. The ratio and rows below are derived. -/
structure ComparisonData extends Sections where
  κ : ℝ
  Λ : ℝ
  b : ℝ
  constants : 1 ≤ κ ∧ Λ = max 8 (max C.H (max κ (max (2 * (C.k.val : ℝ)) toSections.K₁))) ∧
    b = Λ ^ (-16 : ℤ)
  W : Set (Point (C.m + 1))
  restriction : W ∈ C.polarFamily ∧ IsOpen W ∧ W ⊆ O ∧
    ∀ D ∈ toSections.tests, W ⊆ D ∨ W ∩ D = ∅
  U : Set (Point (C.m + 1))
  u : Point (C.m + 1) → ℝ
  B : Set (Point (C.m + 1))
  R : Point (C.m + 1) → Mat (C.m + 1)
  regularity : U ⊆ W ∧ IsOpen U ∧ ContDiffOn ℝ 1 u U ∧ B ⊆ U ∧
    MapsTo u B (Icc (3 / 5 : ℝ) (9 / 10)) ∧ ContDiffOn ℝ 1 R U
  bounds : ∀ y ∈ B, ∀ s ∈ Ioo 0 radius, ∀ v : Point (C.m + 1),
    (R y).det ≠ 0 ∧ ‖R y‖ ≤ Λ ∧
    L.a y * |fderiv ℝ u y v| ≤ Λ * ‖Matrix.toEuclideanLin (R y) v‖ ∧
    L.a y * toSections.Γ y s v ≤ min (b * ‖v‖) (Λ * ‖Matrix.toEuclideanLin (R y) v‖)
  field_bound : ∀ y ∈ B, ∀ z ∈ toCapData.cap ∩ toCapData.dirs y,
    let t := Lift.last y
    let ξ := Lift.base y
    let χ := ‖y‖ ^ ((C.β : ℝ) - 1)
    ‖L.ePar (y, z)‖ + ‖L.ePerp (y, z)‖ ≤
      κ * t * (‖fderiv ℝ C.N ξ (L.b (y, z))‖ + χ * ‖L.Y (y, z)‖) +
      κ * (χ + ‖fderiv ℝ C.N ξ‖) * ‖L.p (y, z)‖
  pair_bound : ∀ y ∈ B, ∀ s ∈ Ioo 0 radius, ∀ z ∈ toCapData.cap ∩ toCapData.dirs y,
    ∀ v : Point (C.m + 1), L.f (y, z) = F (y, s) →
      let p := ‖L.p (y, z)‖ + ‖P (y, s)‖
      L.a y * ‖toCapData.vec y z - V (y, s)‖ ≤ Λ * b * p ∧
      L.a y * |⟪toCapData.vec y z - V (y, s), Matrix.toEuclideanLin (L.gbar y) v⟫| ≤
        Λ * p * ‖Matrix.toEuclideanLin (R y) v‖
  A : ℝ
  K : ℝ
  lower : 1 ≤ A ∧ 1 ≤ K
  stable : ∀ y ∈ B, ∀ j, ∀ v w : Point (C.m + 1),
    ⟪w, Matrix.toEuclideanLin (L.gbar y) w⟫ ≤ 1 →
    |Lift.row R j y w| ≤ A ∧
    |L.a y * dualRow L.gbar R j y v w + Lift.last v * Lift.row R j y w| ≤
      K * sSup (range (fun i ↦ |Lift.row R i y v|))

namespace ComparisonData
variable (D : ComparisonData)

/-- Setting 5.11 (set:cap-comparison), restricted times. -/
def J := times D.C D.W ∩ D.C.ω ⁻¹' D.cap

/-- Setting 5.11 (set:cap-comparison), ordered pairs of times. -/
def pairs := {t : ℝ × ℝ | t.1 ∈ D.J ∧ t.2 ∈ D.J ∧ t.1 < t.2}

/-- Setting 5.11 (set:cap-comparison), the prescribed gradient. -/
def trial (y : Point (D.C.m + 1)) (s : ℝ) :=
  Matrix.toEuclideanLin (D.L.gbar y)⁻¹ (gradient (fun x ↦ D.F (x,s)) y)

/-- Setting 5.11 (set:cap-comparison), equation cap-row. -/
def φ (j : Fin (D.C.m + 1)) (y : Point (D.C.m + 1)) (s : ℝ) :=
  D.L.a y * Lift.row D.R j y (D.trial y s) / deriv (fun t ↦ D.F (y,t)) s

/-- Setting 5.11 (set:cap-comparison), the largest absolute ratio. -/
def ratio (y : Point (D.C.m + 1)) (s : ℝ) := sSup (range (fun i ↦ |D.φ i y s|))

/-- Lemma 5.15 (nri:cap:end) and Lemma 5.19 (nri:separator), energy difference. -/
def diff (G : Point (D.C.m + 1) → ℝ) (t : ℝ) := D.C.energy t - G (D.C.Q t)

end ComparisonData
/-- Lemma 5.12 (lem:cap-square), the estimates for a prescribed pair of gradients. -/
def SquareStatement : Prop :=
  ∀ D : ComparisonData, ∀ y ∈ D.B, ∀ s ∈ Ioo 0 D.radius, ∀ z ∈ D.cap ∩ D.dirs y,
  let t := D.L.a y
  ∀ (v : Point (D.C.m + 1)) (w : Point D.C.k) (R : Matrix (Fin D.C.k) (Fin (D.C.m + 1)) ℝ),
    (∀ c, ‖Matrix.toEuclideanLin R c‖ ≤ D.Γ y s c) →
    t * ‖Matrix.toEuclideanLin (D.R y) v‖ ≤ D.Λ ^ 4 * D.b * ‖w‖ →
    D.cost y v w ≤ D.mass y z →
    let Δ := D.vec y z - v
    ∀ S : ℝ, 0 ≤ S →
    S ^ 2 = ⟪Δ, Matrix.toEuclideanLin (D.L.gbar y) Δ⟫ +
      t ^ (-2 : ℤ) * (‖D.L.p (y, z)‖ ^ 2 + ‖w‖ ^ 2) →
    let Y := D.L.Y (y, z)
    ‖D.L.ePar (y, z)‖ + ‖D.L.ePerp (y, z)‖ ≤ D.Λ ^ 7 * D.b * S ∧
    t * D.Γ y s Y ≤ D.Λ ^ 6 * D.b * S ∧ t * |fderiv ℝ D.u y Y| ≤ D.Λ ^ 4 * S ∧
    D.rate y z - (⟪v, Matrix.toEuclideanLin (D.L.gbar y) Y⟫ +
      ⟪w, Matrix.toEuclideanLin R Y⟫) ≤ -S ^ 2 / 4

/-- Lemma 5.13 (nri:cap:sign), all four parts on a full level. -/
def DownwardStatement : Prop :=
  ∀ D : ComparisonData, ∀ y ∈ D.B, ∀ s ∈ Ioo 0 D.radius, D.ratio y s ≤ 2 * D.b →
  let t := D.L.a y
  ∀ l : Point D.C.k → ℝ,
    (∀ z ∈ D.cap ∩ D.dirs y, deriv (fun r ↦ D.F (y,r)) s * l z =
      D.rate y z - fderiv ℝ (fun x ↦ D.F (x,s)) y (D.L.Y (y, z))) →
    t * ‖D.trial y s - D.V (y, s)‖ ≤ D.C.H * D.b * ‖D.P (y, s)‖ ∧
    t * ‖Matrix.toEuclideanLin (D.R y) (D.V (y, s))‖ ≤ D.Λ ^ 4 * D.b * ‖D.P (y, s)‖ ∧
    (∀ z ∈ D.cap ∩ D.dirs y, D.L.f (y, z) = D.F (y, s) →
      l z < 0 ∧ (4 * D.Λ ^ 5)⁻¹ * |fderiv ℝ D.u y (D.L.Y (y, z))| ≤ -l z) ∧
    (∀ c ∈ times D.C {y}, D.C.ω c ∈ D.cap → D.C.energy c = D.F (y, s) →
      ∃ J ⊆ times D.C D.O, IsOpen J ∧ J.OrdConnected ∧ c ∈ J ∧
      ∃ θ : ℝ → ℝ, ContDiffOn ℝ 1 θ J ∧ MapsTo θ J (Ioo 0 D.radius) ∧ θ c = s ∧
      (∀ r ∈ J, D.C.energy r = D.F (D.C.Q r, θ r)) ∧ deriv θ c = l (D.C.ω c)) ∧
    ∀ i ∈ D.I, ∀ z ∈ D.cap ∩ D.dirs y, D.α i y = s → D.L.f (y, z) = D.F (y, s) →
      l z < fderiv ℝ (D.α i) y (D.L.Y (y, z)) ∧ D.W ⊆ D.X i

/-- Lemma 5.14 (nri:speed). -/
def SpeedStatement : Prop :=
  ∀ D : ComparisonData, ∀ y ∈ D.B, ∀ s ∈ Ioo 0 D.radius, ∀ z ∈ D.cap ∩ D.dirs y,
    D.L.f (y, z) = D.F (y, s) → D.ratio y s ≤ 2 * D.b →
    |fderiv ℝ D.u y (D.L.Y (y, z))| < ‖D.L.Z (y, z)‖

/-- Lemma 5.15 (nri:cap:end). The two endpoint tests differ in which
time is allowed to realize equality. -/
def PassageStatement : Prop :=
  ∀ D : ComparisonData, ∀ y ∈ D.B, ∀ r ∈ ({0,D.radius} : Set ℝ),
    r ∈ closure {s ∈ Ioo 0 D.radius | D.ratio y s ≤ 2 * D.b} →
    let Δ := D.diff (D.E r)
    let Q := {p ∈ D.pairs | Icc p.1 p.2 ⊆ D.J ∧
      ((r = 0 ∧ Δ p.1 ≤ 0 ∧ 0 < Δ p.2) ∨ (r = D.radius ∧ Δ p.1 < 0 ∧ 0 ≤ Δ p.2))}
    (D.W ⊆ D.infEnd r ∨ D.W ⊆ D.zeroEnd r ∨ D.W ⊆ D.endTest r) ∧ Q = ∅

/-- Setting 5.17 (set:hessian). Covariant Hessian of a real function in
the standard basis. The correction is the metric connection of 4.12. -/
def hessian {n : ℕ} (g : Point n → Mat n) (f : Point n → ℝ) (y : Point n) : Mat n :=
  fun i j ↦
    let v := EuclideanSpace.single i (1 : ℝ)
    let w := EuclideanSpace.single j (1 : ℝ)
    fderiv ℝ (fun z ↦ fderiv ℝ f z w) y v - fderiv ℝ f y (Lift.correction g y v w)

namespace ComparisonData
variable (D : ComparisonData)

/-- Setting 5.17 (set:hessian), the tangent norm. -/
def tangentNorm (y v : Point (D.C.m + 1)) := Real.sqrt ⟪v, Matrix.toEuclideanLin (D.L.gbar y) v⟫

/-- Setting 5.17 (set:hessian), the norm on covectors. -/
def dualNorm (y w : Point (D.C.m + 1)) := Real.sqrt ⟪w, Matrix.toEuclideanLin (D.L.gbar y)⁻¹ w⟫

/-- Setting 5.17 (set:hessian), tensor in eq:cap-hessian. -/
def tensor (y : Point (D.C.m + 1)) (s : ℝ) : Mat (D.C.m + 1) :=
  let t := Lift.last y
  let f := fun z ↦ D.F (z,s)
  let d := fderiv ℝ f y (EuclideanSpace.single (Fin.last D.C.m) 1)
  t ^ 2 • hessian D.L.gbar f y - (t * d) • D.L.gbar y

/-- Setting 5.17 (set:hessian), the scaled mixed covector. -/
def mixed (y : Point (D.C.m + 1)) (s : ℝ) :=
  Lift.last y • gradient (fun z ↦ deriv (fun r ↦ D.F (z,r)) s) y

/-- Setting 5.17 (set:hessian), subtract the second label derivative. -/
def theta (y : Point (D.C.m + 1)) (s : ℝ) (v : Point (D.C.m + 1)) :=
  ⟪D.mixed y s, v⟫ - deriv (deriv (fun r ↦ D.F (y,r))) s

/-- Setting 5.17 (set:hessian), radius of the tangent tests. -/
def bound := 1 + D.A / D.b

/-- Setting 5.17 (set:hessian), the sign sets from nri:rec. -/
def signSet (ε : ℝ) (y : Point (D.C.m + 1)) :=
  {s ∈ Ioo 0 D.radius | ∃ v, D.tangentNorm y v < D.bound ∧ 0 < ε * D.theta y s v ∧
    D.dualNorm y (Cap.residual (D.tensor y s) (D.mixed y s) v) <
      (8 * D.bound)⁻¹ * |D.theta y s v|}

end ComparisonData

/-- Setting 5.17 (set:hessian), the regularity constants and boundary condition. -/
structure HessianData extends ComparisonData where
  τ : ℝ
  l : ℝ
  positive : 0 < τ ∧ 0 < l ∧ τ + 2 * b * (K + 1) / l < (8 * toComparisonData.bound)⁻¹
  boundary : ∀ y ∈ U, frontier (toComparisonData.signSet 1 y) ∩ Ioo 0 radius ⊆
    (fun i ↦ α i y) '' I

/-- Lemmas 5.18 and 5.19 (nri:detect, nri:separator), the regularity tests. -/
def HessianData.reg (D : HessianData) (y : Point (D.C.m + 1)) (s : ℝ)
    (j : Fin (D.C.m + 1)) : Prop :=
  D.l ≤ |deriv (D.φ j y) s| ∧
  D.L.a y * D.dualNorm y (gradient (fun z ↦ D.φ j z s) y) ≤ D.τ * |deriv (D.φ j y) s|

/-- Lemma 5.18 (nri:detect). -/
def DetectionStatement : Prop :=
  ∀ D : HessianData, ∀ y ∈ D.B, ∀ s ∈ Ioo 0 D.radius, ∀ j,
    |D.φ j y s| = D.ratio y s → D.ratio y s ∈ Icc D.b (2 * D.b) → D.reg y s j →
    let d := deriv (fun r ↦ |D.φ j y r|) s
    d ≠ 0 ∧ s ∈ D.signSet (Real.sign d) y

/-- Lemma 5.19 (nri:separator), the simultaneous two-time sign comparisons. -/
def SeparationStatement : Prop :=
  ∀ D : HessianData, ∀ y ∈ D.B, ∀ r ∈ Ioo 0 D.radius, ∀ lam ∈ Ioo D.b (2 * D.b),
  ∀ z : Fin 2 → Point D.C.k, (∀ i, z i ∈ D.cap ∩ D.dirs y ∧
    ‖D.L.Z (y,z i)‖ ≤ |fderiv ℝ D.u y (D.L.Y (y,z i))|) →
  D.L.f (y,z 0) < D.F (y,r) → D.F (y,r) < D.L.f (y,z 1) → D.ratio y r < D.b →
  (∀ s ∈ Ioo 0 D.radius, ∀ j, |D.φ j y s| = lam → D.reg y s j) →
  {p ∈ D.pairs | Icc p.1 p.2 ⊆ D.J ∧ ∀ G ∈ D.graphs, ∀ i : Fin 2,
    Real.sign (D.diff G (if i = 0 then p.1 else p.2)) =
      Real.sign (D.L.f (y,z i) - G y)} = ∅

/-- Lemma 5.18 (nri:detect), the nonzero derivative conclusion from regularity. -/
theorem exit_nonzero (D : HessianData) (y : Point (D.C.m + 1)) (s : ℝ)
    (j : Fin (D.C.m + 1)) (he : |D.φ j y s| = D.ratio y s)
    (hr : D.ratio y s ∈ Icc D.b (2 * D.b)) (hreg : D.reg y s j) :
    deriv (fun r ↦ |D.φ j y r|) s ≠ 0 := by
  have hΛ : 0 < D.Λ := by
    rw [D.constants.2.1]
    exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hb : 0 < D.b := by rw [D.constants.2.2]; positivity
  have hφ : D.φ j y s ≠ 0 := abs_pos.mp (he.symm ▸ hb.trans_le hr.1)
  have hd : deriv (D.φ j y) s ≠ 0 := abs_pos.mp (D.positive.2.1.trans_le hreg.1)
  have hf := (differentiableAt_of_deriv_ne_zero hd).hasDerivAt
  rcases lt_or_gt_of_ne hφ with h | h
  · have hh := (hasDerivAt_abs_neg h).comp s hf
    change deriv ((|·|) ∘ D.φ j y) s ≠ 0
    rw [hh.deriv]
    simp [hd]
  · have hh := (hasDerivAt_abs_pos h).comp s hf
    change deriv ((|·|) ∘ D.φ j y) s ≠ 0
    rw [hh.deriv]
    simp [hd]

/-- Lemma 5.19 (nri:separator), a slow energy position cannot be realized
at a small ratio, conditional on Lemma 5.14. -/
theorem slow_position (hspeed : SpeedStatement) (D : ComparisonData) {y : Point (D.C.m + 1)}
    (hy : y ∈ D.B) {s : ℝ} (hs : s ∈ Ioo 0 D.radius) {z : Point D.C.k}
    (hz : z ∈ D.cap ∩ D.dirs y) (he : D.L.f (y, z) = D.F (y, s))
    (hslow : ‖D.L.Z (y, z)‖ ≤ |fderiv ℝ D.u y (D.L.Y (y, z))|) :
    2 * D.b < D.ratio y s := by
  exact lt_of_not_ge fun h ↦ (hspeed D y hy s hs z hz he h).not_ge hslow

#print axioms exit_nonzero
#print axioms slow_position

end DefinableGradient.Bands
