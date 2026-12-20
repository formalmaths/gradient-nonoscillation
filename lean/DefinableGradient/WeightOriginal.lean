module

public import DefinableGradient.ProjectionOriginal
import Mathlib.Tactic.Linarith

/-! # Lemma 2.11 (lem:weight), the graph of the radial observation
-/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix MvPolynomial
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Weight

/-- Lemma 2.11(i) (lem:weight), eq:weight-projection.
Encode Y ≠ 0, a > 0, aˢ(YᵀY)ʳ = 1 and Z = aY by polynomial signs.
Keep the auxiliary coordinate a for the projection theorem. -/
theorem weight_lift_signs (q : ℕ+) (r s : ℕ) :
    ∃ (P : Fin (q.val + 3) → MvPolynomial ((Fin q ⊕ Fin q) ⊕ Fin 1) ℝ)
      (S : Set (Fin (q.val + 3) → SignType)),
      ∀ (y z : Point q) (a : Fin 1 → ℝ),
        (fun i ↦ SignType.sign (eval (Sum.elim (Sum.elim y.ofLp z.ofLp) a) (P i))) ∈ S ↔
          y ≠ 0 ∧ 0 < a 0 ∧ a 0 ^ s * ⟪y, y⟫ ^ r = 1 ∧ z = a 0 • y := by
  let Y : Fin q → MvPolynomial ((Fin q ⊕ Fin q) ⊕ Fin 1) ℝ := fun i ↦ X (.inl (.inl i))
  let Z : Fin q → MvPolynomial ((Fin q ⊕ Fin q) ⊕ Fin 1) ℝ := fun i ↦ X (.inl (.inr i))
  let A : MvPolynomial ((Fin q ⊕ Fin q) ⊕ Fin 1) ℝ := X (.inr 0)
  let D := ∑ i : Fin q, Y i * Y i
  let P : Fin (q.val + 3) → MvPolynomial ((Fin q ⊕ Fin q) ⊕ Fin 1) ℝ :=
    Fin.cons D (Fin.cons A (Fin.cons (A^s * D^r - 1) (fun i ↦ Z i - A * Y i)))
  let S : Set (Fin (q.val + 3) → SignType) :=
    {σ | σ 0 = 1 ∧ σ (Fin.succ 0) = 1 ∧ σ (Fin.succ (Fin.succ 0)) = 0 ∧
      ∀ i : Fin q, σ i.succ.succ.succ = 0}
  refine ⟨P,S,?_⟩
  intro y z a
  have hd : eval (Sum.elim (Sum.elim y.ofLp z.ofLp) a) D = ⟪y,y⟫ := by
    rw [PiLp.inner_apply]
    simp [D,Y,sq]
  have hy : 0 < ⟪y,y⟫ ↔ y ≠ 0 := by
    rw [real_inner_self_eq_norm_sq,sq_pos_iff,norm_ne_zero_iff]
  simp only [S,mem_ofPred_eq,P,Fin.cons_zero,Fin.cons_succ,map_sub,map_mul,map_pow,
    map_one,hd,Y,Z,A,eval_X,Sum.elim_inl,Sum.elim_inr,sign_eq_one_iff,sign_eq_zero_iff,
    sub_eq_zero,hy]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h ↦ PiLp.ext h,fun he i ↦ congrArg (fun v : Point q ↦ v i) he⟩

#print axioms weight_lift_signs

/-- Lemma 2.11(i) (lem:weight). Apply the projection
theorem to the polynomial graph in (Y,Z,a). The coefficient matrix
of Z = aY has one nonzero column, hence full column rank on Y ≠ 0. -/
theorem psi_semialgebraic_original (q : ℕ+) (β : ℚ) (hβ : β ∈ Ioc (0 : ℚ) 1) :
    Semialgebraic (psi (q := q) β) := by
  obtain ⟨r,s,hs,hrs⟩ := exponents β hβ.2
  obtain ⟨P,S,hP⟩ := weight_lift_signs q r s
  let A : Matrix (Fin q) (Fin 1) (MvPolynomial (Fin q ⊕ Fin q) ℝ) :=
    Matrix.of fun i _ ↦ X (.inl i)
  let b : Fin q → MvPolynomial (Fin q ⊕ Fin q) ℝ := fun i ↦ X (.inr i)
  have hlin (x : Fin q ⊕ Fin q → ℝ) (a : Fin 1 → ℝ)
      (h : (fun i ↦ SignType.sign (eval (Sum.elim x a) (P i))) ∈ S) :
      Function.Injective (A.map (eval x)).mulVec ∧
        (A.map (eval x)) *ᵥ a = (eval x) ∘ b := by
    let y : Point q := toLp 2 (fun i ↦ x (.inl i))
    let z : Point q := toLp 2 (fun i ↦ x (.inr i))
    have hx : Sum.elim y.ofLp z.ofLp = x := by funext i; cases i <;> rfl
    obtain ⟨hy,_,_,hz⟩ := (hP y z a).mp (by rw [hx]; exact h)
    have hc (a : Fin 1 → ℝ) (i : Fin q) :
        ((A.map (eval x)) *ᵥ a) i = a 0 * y i := by
      simp [A,y,mulVec,dotProduct,mul_comm]
    constructor
    · intro u v he
      obtain ⟨i,hi⟩ : ∃ i, y i ≠ 0 := by
        by_contra! hn
        exact hy (PiLp.ext hn)
      have hh := congrFun he i
      rw [hc,hc] at hh
      funext j
      rw [Subsingleton.elim j 0]
      exact mul_right_cancel₀ hi hh
    · funext i
      rw [hc,Function.comp_apply]
      unfold b
      rw [eval_X]
      exact congrArg (fun v : Point q ↦ v i) hz.symm
  let l : ℕ+ := ⟨q.val+3,by omega⟩
  obtain ⟨n,T,Q,hQ⟩ := Projection.linear_projection (r := l) P S A b hlin
  refine ⟨n,T,Q,?_⟩
  intro y z
  rw [psi_graph hs hrs]
  refine Iff.trans ?_ (hQ (Sum.elim y.ofLp z.ofLp))
  constructor
  · rintro ⟨hy,a,ha,haz,he⟩
    exact ⟨fun _ ↦ a,(hP y z _).mpr ⟨hy,ha,haz,he⟩⟩
  · rintro ⟨a,ha⟩
    obtain ⟨hy,ha',haz,he⟩ := (hP y z a).mp ha
    exact ⟨hy,a 0,ha',haz,he⟩

#print axioms psi_semialgebraic_original

/-- Lemma 2.11 (lem:weight). All four conclusions
for arbitrary χ and Ψ satisfying the source equations. Use the
projection proof for (i) and the established original estimates. -/
theorem weighted_speed_original (q : ℕ+) (β : ℚ) (hβ : β ∈ Ioc (0 : ℚ) 1)
    (χ : ↥(V q) → Ioi (0 : ℝ)) (Ψ : ↥(V q) → Point q)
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
  exact ⟨psi_semialgebraic_original q β hβ,psi_regular β,psi_norm β,psi_speed β hβ⟩

#check @weighted_speed
#check @weighted_speed_original
#print axioms weighted_speed_original

end DefinableGradient.Weight
