module

public import DefinableGradient.ProjectionOriginal
public import DefinableGradient.HolderOriginalGraph
public import DefinableGradient.HolderOriginalModulus
public import DefinableGradient.HolderOriginalTest
public import DefinableGradient.HolderOriginalCurve
public import DefinableGradient.HolderOriginalOrbit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Proposition 9.4 (nri:holderexample), projection through the linear shear equations -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Examples
open Shear

local notation "rot" => Matrix.toEuclideanLin Shear.J

open MvPolynomial

variable {k : ℕ} {v : Point 3 → Point 2}

/-- Proposition 9.4(i) (nri:holderexample).
Use the same graph and projection as in the manuscript, applying
Tarski–Seidenberg for sign loci with linear constraints. Two of the
nine equations for B have coefficient matrix −I in the auxiliary
variables. Hence this projection falls within the verified theorem. -/
theorem power_semialgebraic_projection (hk : 2 ≤ k) (hv0 : v 0 = 0) (hv :
    ∀ x y, triple x y ≠ 0 →
      v (triple x y) = (2 * x ^ (2 * k - 1) * (x ^ (2 * k) + ‖y‖ ^ 2)⁻¹) • rot y) :
    Weight.Semialgebraic (m := 3) (n := 9) (E := univ)
      (fun w ↦ matrixCoords ((B ∘ v) w.val)) := by
  obtain ⟨P,S,hP⟩ := power_graph_signs hk hv0 hv
  let ij := finProdFinEquiv (m := 3) (n := 3)
  let A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 ⊕ Fin 9) ℝ) := -1
  let b : Fin 2 → MvPolynomial (Fin 3 ⊕ Fin 9) ℝ :=
    fun j ↦ X (.inr (ij (0,j.succ)))
  have hlin (w : Fin 3 ⊕ Fin 9 → ℝ) (u : Fin 2 → ℝ)
      (hs : (fun i ↦ SignType.sign (eval (Sum.elim w u) (P i))) ∈ S) :
      Function.Injective (A.map (eval w)).mulVec ∧
        (A.map (eval w)) *ᵥ u = (eval w) ∘ b := by
    let x : Point 3 := toLp 2 (fun i ↦ w (.inl i))
    let z : Point 9 := toLp 2 (fun i ↦ w (.inr i))
    let y : Point 2 := toLp 2 u
    have h : Sum.elim x.ofLp z.ofLp = w := by
      funext i
      cases i <;> rfl
    have hz := ((hP x z y).mp (by rw [h]; exact hs)).2
    have hA : A.map (eval w) = -1 := by
      rw [← RingHom.mapMatrix_apply]
      unfold A
      rw [map_neg,map_one]
    rw [hA]
    constructor
    · intro s t he
      simpa only [Matrix.neg_mulVec,Matrix.one_mulVec,neg_inj] using he
    · rw [Matrix.neg_mulVec,Matrix.one_mulVec]
      funext j
      have hcoord : (-u) j = matrixCoords (B y) (ij (0,j.succ)) := by
        simp only [matrixCoords,ij,WithLp.ofLp_toLp,Equiv.symm_apply_apply]
        fin_cases j <;> simp [B,y]
      rw [hcoord,hz]
      simp [z,b]
  obtain ⟨r,T,Q,hQ⟩ := Projection.linear_projection (r := 14) P S A b hlin
  refine ⟨r,T,Q,?_⟩
  intro w z
  refine Iff.trans ?_ (hQ (Sum.elim w.ofLp z.ofLp))
  constructor
  · rintro ⟨_,he⟩
    exact ⟨(v w).ofLp,(hP w z (v w)).mpr ⟨rfl,he⟩⟩
  · rintro ⟨u,hu⟩
    obtain ⟨hy,he⟩ := (hP w z (toLp 2 u)).mp hu
    exact ⟨mem_univ _,(congrArg (fun y ↦ matrixCoords (B y)) hy.symm).trans he⟩

#print axioms power_semialgebraic_projection

/-- Proposition 9.4 (nri:holderexample).
All ten clauses with the projection theorem for linear constraints
applied to the original composite graph in part (i). -/
theorem holder_projection_original : HolderExampleStatement := by
  intro j e b h data k hk α hα F hF v hv0 hv M hM a c θ hθ
  rw [data.rotation] at hv
  rw [funext data.circle] at hθ
  rw [hM,funext data.metric]
  have hpos : MetricValues univ (B ∘ v) := by
    intro w _
    have hb := (shear_original j e b h data (v w)).1
    rw [data.metric] at hb
    exact ⟨hb.1,hb.2.1⟩
  exact ⟨⟨power_semialgebraic_projection hk hv0 hv,power_analytic hv⟩,hpos,power_hessian hF,
    power_order hk hv0 hv,power_modulus hk hα hv0 hv,power_failure hk hv,
    fun _ ht ↦ power_flow hθ hk hF hv ht,power_limit hθ hk,power_length hθ hk,
    fun _ hT ↦ power_crossings hθ hT⟩

#print HolderExampleStatement
#check @holder_projection_original
#print axioms holder_projection_original

end DefinableGradient.Examples

