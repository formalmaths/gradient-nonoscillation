module

public import DefinableGradient.DecayAtEndpoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Radial weight and weighted speed
Definitions 2.9–2.10 and Lemma 2.11 of the definable gradient preprint.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace
namespace DefinableGradient.Weight

variable {q : ℕ+}

open MvPolynomial

/-- Definition 2.9 (`def:semialgebraic`). Use the disjoint union of coordinate
indices for the graph. A point of the graph is characterized by membership of
its polynomial sign vector in an arbitrary subset of the finite sign cube. -/
def Semialgebraic {m n : ℕ+} {E : Set (Point m)} (f : ↥E → Point n) : Prop :=
  ∃ (r : ℕ+) (S : Set (Fin r → SignType))
    (p : Fin r → MvPolynomial (Fin m ⊕ Fin n) ℝ),
    ∀ y : Point m, ∀ z : Point n,
      (∃ hy : y ∈ E, f ⟨y,hy⟩ = z) ↔
        (fun i ↦ SignType.sign (eval (Sum.elim y.ofLp z.ofLp) (p i))) ∈ S

/-- Definition 2.10 (`def:weight`). The punctured Euclidean space. -/
def V (q : ℕ+) : Set (Point q) := {y | y ≠ 0}

/-- Definition 2.10(i) (`def:weight`). The positive scalar weight. -/
def chi (β : ℚ) (y : ↥(V q)) : Set.Ioi (0 : ℝ) :=
  ⟨‖y.val‖ ^ ((β : ℝ) - 1), Real.rpow_pos_of_pos (norm_pos_iff.mpr y.property) _⟩

/-- Definition 2.10(ii) (`def:weight`). The radially weighted vector. -/
def psi (β : ℚ) (y : ↥(V q)) : Point q := (chi β y).val • y.val

/-- An ambient representative for derivatives on the open set V.
The value at zero plays no role in the within-derivative. -/
def extend (g : ↥(V q) → Point q) (y : Point q) : Point q :=
  open Classical in if h : y ∈ V q then g ⟨y,h⟩ else 0

/-- Lemma 2.11 (`lem:weight`). Choose the polynomial exponents from 1 − β. -/
theorem exponents (β : ℚ) (hβ : β ≤ 1) :
    ∃ (r s : ℕ), 0 < s ∧ (1 - (β : ℝ)) * s = 2 * r := by
  let t := 1 - β
  have ht : 0 ≤ t.num := Rat.num_nonneg.mpr (sub_nonneg.mpr hβ)
  refine ⟨t.num.toNat, 2 * t.den, by have := t.den_pos; positivity, ?_⟩
  have hcast : (1 - (β : ℝ)) = (t : ℝ) := by simp [t]
  have hd : (t.den : ℝ) ≠ 0 := by exact_mod_cast t.den_pos.ne'
  rw [hcast, Rat.cast_def, Nat.cast_mul, Nat.cast_ofNat,
    ← Int.cast_natCast t.num.toNat, Int.toNat_of_nonneg ht]
  field_simp

/-- Lemma 2.11, equation (2.4) (`eq:weight-polynomial`).
The positive root is unique even when the numerator r is zero. -/
theorem chi_graph {β : ℚ} {r s : ℕ} (hs : 0 < s)
    (hrs : (1 - (β : ℝ)) * s = 2 * r) (y : ↥(V q)) (a : ℝ) (ha : 0 < a) :
    (chi β y).val = a ↔ a ^ s * ⟪y.val,y.val⟫ ^ r = 1 := by
  have hy : 0 < ‖y.val‖ := norm_pos_iff.mpr y.property
  have hχ : (chi β y).val ^ s * ⟪y.val,y.val⟫ ^ r = 1 := by
    dsimp [chi]
    rw [real_inner_self_eq_norm_sq, ← Real.rpow_mul_natCast hy.le, ← pow_mul,
      ← Real.rpow_natCast, ← Real.rpow_add hy, Nat.cast_mul, Nat.cast_ofNat]
    have h : ((β : ℝ) - 1) * s + 2 * r = 0 := by linarith
    rw [h, Real.rpow_zero]
  refine ⟨fun h ↦ h ▸ hχ, fun h ↦ ?_⟩
  have hd : 0 < ⟪y.val,y.val⟫ ^ r := by rw [real_inner_self_eq_norm_sq]; positivity
  exact (pow_left_inj₀ (chi β y).property.le ha.le hs.ne').mp
    (mul_right_cancel₀ hd.ne' (hχ.trans h.symm))

/-- Lemma 2.11, equation (2.5) (`eq:weight-projection`).
The graph of Ψ is the projection of the graph with positive scalar witness a. -/
theorem psi_graph {β : ℚ} {r s : ℕ} (hs : 0 < s)
    (hrs : (1 - (β : ℝ)) * s = 2 * r) (y z : Point q) :
    (∃ hy : y ∈ V q, psi β ⟨y,hy⟩ = z) ↔
      y ≠ 0 ∧ ∃ a : ℝ, 0 < a ∧ a ^ s * ⟪y,y⟫ ^ r = 1 ∧ z = a • y := by
  constructor
  · rintro ⟨hy, rfl⟩
    let x : ↥(V q) := ⟨y,hy⟩
    exact ⟨hy, (chi β x).val, (chi β x).property,
      (chi_graph hs hrs x _ (chi β x).property).mp rfl, rfl⟩
  · rintro ⟨hy, a, ha, h, rfl⟩
    exact ⟨hy, congrArg (fun b : ℝ ↦ b • y) ((chi_graph hs hrs ⟨y,hy⟩ a ha).mpr h)⟩

/-! ### Explicit elimination for the projection in (2.5)

This replaces only the appeal to the general Tarski–Seidenberg theorem by a
proof for this projection. Write D = ⟪y,y⟫ and T = ⟪y,z⟫. Since D > 0, the
only possible witness is a = T/D. Clear the positive denominator. -/

/-- Alternative proof of the projection step of 2.11(i) (`lem:weight`).
Four families of polynomial constraints characterize the image. -/
theorem eliminate_scalar (y z : Point q) (r s : ℕ) :
    (y ≠ 0 ∧ ∃ a : ℝ, 0 < a ∧ a ^ s * ⟪y,y⟫ ^ r = 1 ∧ z = a • y) ↔
    0 < ⟪y,y⟫ ∧ 0 < ⟪y,z⟫ ∧ ⟪y,z⟫ ^ s * ⟪y,y⟫ ^ r - ⟪y,y⟫ ^ s = 0 ∧
      ∀ i, ⟪y,y⟫ * z i - ⟪y,z⟫ * y i = 0 := by
  constructor
  · rintro ⟨hy, a, ha, he, rfl⟩
    have hd : 0 < ⟪y,y⟫ := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.mpr hy) _
    rw [real_inner_smul_right]
    refine ⟨hd, mul_pos ha hd, ?_, ?_⟩
    · rw [mul_pow, mul_right_comm, he, one_mul, sub_self]
    · intro i
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
  · rintro ⟨hd, ht, he, hz⟩
    refine ⟨fun hy ↦ by simp [hy] at hd, ⟪y,z⟫ / ⟪y,y⟫, div_pos ht hd, ?_, ?_⟩
    · rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_pos hd s).ne', one_mul]
      exact sub_eq_zero.mp he
    · apply PiLp.ext
      intro i
      rw [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hd.ne', mul_comm]
      exact sub_eq_zero.mp (hz i)

/-- Alternative projection proof for Lemma 2.11(i). Encode the four
families of constraints by one finite vector of polynomial signs. -/
theorem projected_semialgebraic (β : ℚ) (hβ : β ≤ 1) :
    Semialgebraic (psi (q := q) β) := by
  obtain ⟨r,s,hs,hrs⟩ := exponents β hβ
  let D : MvPolynomial (Fin q ⊕ Fin q) ℝ :=
    ∑ i : Fin q, X (Sum.inl i) * X (Sum.inl i)
  let T : MvPolynomial (Fin q ⊕ Fin q) ℝ :=
    ∑ i : Fin q, X (Sum.inr i) * X (Sum.inl i)
  let P : Fin (q.val + 3) → MvPolynomial (Fin q ⊕ Fin q) ℝ :=
    Fin.cons D (Fin.cons T (Fin.cons (T^s * D^r - D^s)
      (fun i ↦ D * X (Sum.inr i) - T * X (Sum.inl i))))
  let S : Set (Fin (q.val + 3) → SignType) :=
    {σ | σ 0 = 1 ∧ σ (Fin.succ 0) = 1 ∧ σ (Fin.succ (Fin.succ 0)) = 0 ∧
      ∀ i : Fin q, σ i.succ.succ.succ = 0}
  refine ⟨⟨q.val + 3, by omega⟩, S, P, ?_⟩
  intro y z
  have hd : eval (Sum.elim y.ofLp z.ofLp) D = ⟪y,y⟫ := by
    rw [PiLp.inner_apply]
    simp [D, sq]
  have ht : eval (Sum.elim y.ofLp z.ofLp) T = ⟪y,z⟫ := by
    simp [T, PiLp.inner_apply]
  rw [psi_graph hs hrs, eliminate_scalar]
  change _ ↔ (fun i : Fin (q.val + 3) ↦
    SignType.sign (eval (Sum.elim y.ofLp z.ofLp) (P i))) ∈ S
  simp only [S, Set.mem_ofPred_eq, P, Fin.cons_zero, Fin.cons_succ, map_sub, map_mul,
    map_pow, eval_X, Sum.elim_inl, Sum.elim_inr, hd, ht, sign_eq_one_iff, sign_eq_zero_iff]


/-! ### The analytic estimates -/

/-- Lemma 2.11 (`lem:weight`). Pointwise formula for the representative. -/
theorem extend_psi (β : ℚ) :
    extend (psi (q := q) β) = fun y : Point q ↦ ‖y‖ ^ ((β : ℝ) - 1) • y := by
  funext y
  by_cases h : y = 0
  · simp [extend, V, h]
  · rw [extend, dite_eq_left (show y ∈ V q from h)]
    rfl

/-- Lemma 2.11(iii) (`lem:weight`). Norm of the radial map. -/
theorem psi_norm (β : ℚ) (y : ↥(V q)) : ‖psi β y‖ = ‖y.val‖ ^ (β : ℝ) := by
  have hy : 0 < ‖y.val‖ := norm_pos_iff.mpr y.property
  rw [psi, norm_smul, Real.norm_of_nonneg (chi β y).property.le, chi]
  simp only [Real.rpow_sub_one hy.ne', div_mul_cancel₀ _ hy.ne']

/-- Lemma 2.11(ii) (`lem:weight`). Away from the origin both factors are smooth. -/
theorem psi_regular (β : ℚ) :
    ContDiffOn ℝ 1 (extend (psi (q := q) β)) (V q) := by
  rw [extend_psi]
  intro y hy
  have h : ContDiffAt ℝ 1 (fun x : Point q ↦ ‖x‖) y := contDiffAt_norm ℝ hy
  exact ((h.rpow_const_of_ne (norm_ne_zero_iff.mpr hy)).smul contDiffAt_id).contDiffWithinAt

/-- Chain rule for the scalar weight on the punctured space (Lemma 2.11). -/
theorem norm_power_derivative (y : Point q) (hy : y ≠ 0) (p : ℝ) :
    HasFDerivAt (fun x : Point q ↦ ‖x‖ ^ p) ((p * ‖y‖ ^ (p - 2)) • innerSL ℝ y) y := by
  apply HasStrictFDerivAt.hasFDerivAt
  convert (hasStrictFDerivAt_norm_sq y).rpow_const (p := p / 2) (by simp [hy]) using 0
  simp_rw [← Real.rpow_natCast_mul (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  ring_nf

/-- Lemma 2.11(iv) (`lem:weight`). The derivative in tangential and radial components. -/
theorem psi_derivative (β : ℚ) (y : ↥(V q)) (v : Point q) :
    let e := ‖y.val‖⁻¹ • y.val
    let u := v - ⟪e,v⟫ • e
    fderivWithin ℝ (extend (psi β)) (V q) y.val v =
      (chi β y).val • (u + ((β : ℝ) * ⟪e,v⟫) • e) := by
  have hy : 0 < ‖y.val‖ := norm_pos_iff.mpr y.property
  have h := (norm_power_derivative y.val y.property ((β : ℝ) - 1)).smul (hasFDerivAt_id y.val)
  have hV : IsOpen (V q) := isOpen_ne_fun continuous_id continuous_const
  rw [extend_psi, fderivWithin_of_isOpen hV y.property]
  rw [show (fun x : Point q ↦ ‖x‖ ^ ((β : ℝ) - 1) • x) =
    (fun x : Point q ↦ ‖x‖ ^ ((β : ℝ) - 1)) • (id : Point q → Point q) from rfl, h.fderiv]
  simp only [id_eq, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, coe_innerSL_apply, smul_eq_mul,
    chi, real_inner_smul_left]
  rw [Real.rpow_sub hy ((β : ℝ) - 1) 2, Real.rpow_two, div_eq_mul_inv, ← inv_pow]
  module

/-- Lemma 2.11, equation `eq:weight-squares`. The radial component is scaled
by β, while the tangential component is unchanged before multiplication by χ. -/
theorem psi_squares (β : ℚ) (hβ : β ∈ Set.Ioc (0 : ℚ) 1) (y : ↥(V q)) (v : Point q) :
    let e := ‖y.val‖⁻¹ • y.val
    let u := v - ⟪e,v⟫ • e
    let a := (chi β y).val
    let w := fderivWithin ℝ (extend (psi β)) (V q) y.val v
    (β : ℝ)^2 * a^2 * ‖v‖^2 ≤ ‖w‖^2 ∧
    ‖w‖^2 = a^2 * (‖u‖^2 + (β : ℝ)^2 * ⟪e,v⟫^2) ∧
    ‖w‖^2 ≤ a^2 * ‖v‖^2 := by
  intro e u a w
  have hy : 0 < ‖y.val‖ := norm_pos_iff.mpr y.property
  have he : ‖e‖ = 1 := by
    dsimp [e]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hy.ne']
  have hor : ⟪u,e⟫ = 0 := by
    dsimp [u]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, real_inner_comm]
    ring
  have hpy (b : ℝ) : ‖u + b • e‖^2 = ‖u‖^2 + b^2 := by
    have hp : ⟪u, b • e⟫ = 0 := by rw [real_inner_smul_right, hor, mul_zero]
    simpa only [← sq, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs] using
      norm_add_sq_eq_norm_sq_add_norm_sq_real hp
  have hv : ‖v‖^2 = ‖u‖^2 + ⟪e,v⟫^2 := by
    simpa only [show u + ⟪e,v⟫ • e = v from sub_add_cancel _ _] using hpy ⟪e,v⟫
  have hw : ‖w‖^2 = a^2 * (‖u‖^2 + (β : ℝ)^2 * ⟪e,v⟫^2) := by
    have hw' : w = a • (u + ((β : ℝ) * ⟪e,v⟫) • e) := psi_derivative β y v
    rw [hw', norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hpy, mul_pow]
  have hb : 0 ≤ (β : ℝ) := by exact_mod_cast hβ.1.le
  have hb' : (β : ℝ) ≤ 1 := by exact_mod_cast hβ.2
  have hs : (β : ℝ)^2 ≤ 1 := by simpa using pow_le_one₀ hb hb' (n := 2)
  refine ⟨?_, hw, ?_⟩
  · rw [hw, hv, mul_comm ((β : ℝ)^2), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg a)
    rw [mul_add]
    exact add_le_add (by simpa using mul_le_mul_of_nonneg_right hs (sq_nonneg ‖u‖)) le_rfl
  · rw [hw, hv]
    gcongr
    simpa using mul_le_mul_of_nonneg_right hs (sq_nonneg ⟪e,v⟫)

/-- Lemma 2.11(iv) (`lem:weight`). Taking the nonnegative square roots. -/
theorem psi_speed (β : ℚ) (hβ : β ∈ Set.Ioc (0 : ℚ) 1) (y : ↥(V q)) (v : Point q) :
    (β : ℝ) * (chi β y).val * ‖v‖ ≤ ‖fderivWithin ℝ (extend (psi β)) (V q) y.val v‖ ∧
    ‖fderivWithin ℝ (extend (psi β)) (V q) y.val v‖ ≤ (chi β y).val * ‖v‖ := by
  have hb : 0 < (β : ℝ) := by exact_mod_cast hβ.1
  have ha : 0 < (chi β y).val := (chi β y).property
  obtain ⟨hl, _, hu⟩ := psi_squares β hβ y v
  constructor
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    simpa only [mul_pow] using hl
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    simpa only [mul_pow] using hu

/-- Lemma 2.11 (`lem:weight`), all four conclusions for any χ and Ψ
satisfying the given formulas. Part (i) uses the explicit projection proof. -/
theorem weighted_speed (q : ℕ+) (β : ℚ) (hβ : β ∈ Set.Ioc (0 : ℚ) 1)
    (χ : ↥(V q) → Set.Ioi (0 : ℝ)) (Ψ : ↥(V q) → Point q)
    (hχ : ∀ y, (χ y).val = ‖y.val‖ ^ ((β : ℝ) - 1))
    (hΨ : ∀ y, Ψ y = (χ y).val • y.val) :
    Semialgebraic Ψ ∧
    ContDiffOn ℝ 1 (extend Ψ) (V q) ∧
    (∀ y, ‖Ψ y‖ = ‖y.val‖ ^ (β : ℝ)) ∧
    ∀ y, ∀ v : Point q, (β : ℝ) * (χ y).val * ‖v‖ ≤
      ‖fderivWithin ℝ (extend Ψ) (V q) y.val v‖ ∧
      ‖fderivWithin ℝ (extend Ψ) (V q) y.val v‖ ≤ (χ y).val * ‖v‖ := by
  have hx : χ = chi β := funext fun y ↦ Subtype.ext (hχ y)
  subst χ
  have hp : Ψ = psi β := funext hΨ
  subst Ψ
  exact ⟨projected_semialgebraic β hβ.2, psi_regular β, psi_norm β, psi_speed β hβ⟩

#print axioms Semialgebraic
#print axioms V
#print axioms chi
#print axioms psi
#print axioms extend
#print axioms exponents
#print axioms chi_graph
#print axioms psi_graph
#print axioms eliminate_scalar
#print axioms projected_semialgebraic
#print axioms extend_psi
#print axioms psi_norm
#print axioms psi_regular
#print axioms norm_power_derivative
#print axioms psi_derivative
#print axioms psi_squares
#print axioms psi_speed
#print axioms weighted_speed

end DefinableGradient.Weight
