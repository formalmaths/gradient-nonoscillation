module

public import DefinableGradient.CapHessMatrices

/-! # The definable sign sets and their finite interior boundaries -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Cap.Boundary
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp Levels.Choice
variable {S : OMinimal} {n : ℕ+} {ρ Y θ : ℝ} {U 𝓣 O D G B μ ν N N' Θ V}
  (H : SignData S n ρ Y θ U 𝓣 O D G B μ ν N N' Θ V)
local notation "m" => n.val
local notation "X" => Point n × ℝ
include H

open Cover

/-- Lemma 5.16 (lem:cap-hessian, it:cap-open).
The joint sign incidence in ordered coordinates. -/
theorem joint_def (e : ℝ) (he : IsSign e) :
    ScalarFamily S (fun y ↦ {s : ℝ | y ∈ O ∧ s ∈ V e y}) := by
  apply iff_test (matrices H e)
  intro i
  let y := fstCoord m 1 i
  let s := i (Fin.last m)
  have h (hy : y ∈ O) (hs : s ∈ Ioo 0 ρ) :
      s ∈ V e y ↔ ∃ v, witness Y θ e (G y) (G y)⁻¹ (B (y,s)) (μ (y,s)) (ν (y,s)) v := by
    have hd : (y,s) ∈ D := by rw [H.domain]; exact ⟨hy,hs⟩
    rw [H.test _ hy _ he]
    simp only [mem_ofPred_eq,hs,true_and,witness,H.norm _ hy,H.theta _ hd,H.dual _ hy]
  change ((y ∈ O ∧ s ∈ Ioo 0 ρ) ∧
    (∃ v, witness Y θ e (G y) (G y)⁻¹ (B (y,s)) (μ (y,s)) (ν (y,s)) v)) ↔
    (y ∈ O ∧ s ∈ V e y)
  constructor
  · rintro ⟨⟨hy,hs⟩,hv⟩
    exact ⟨hy,(h hy hs).mpr hv⟩
  · rintro ⟨hy,hv⟩
    have hs : s ∈ Ioo 0 ρ := by
      rw [H.test _ hy _ he] at hv
      exact hv.1
    exact ⟨⟨hy,hs⟩,(h hy hs).mp hv⟩

/-- Lemma 5.16 (lem:cap-hessian, it:cap-open).
Take the section at a fixed base of both joint assertions. -/
theorem fibers (y : Point n) (hy : y ∈ O) (e : ℝ) (he : IsSign e) :
    IsOpen (V e y) ∧ S.DefSet (singletonCoord '' V e y) := by
  constructor
  · have h : V e y = (fun s ↦ (y,s)) ⁻¹' {z ∈ D | z.2 ∈ V e z.1} := by
      ext s
      constructor
      · intro hs
        refine ⟨?_,hs⟩
        rw [H.test _ hy _ he] at hs
        rw [H.domain]
        exact ⟨hy,hs.1⟩
      · exact fun h ↦ h.2
    rw [h]
    exact (joint_open H e he).preimage (continuous_const.prodMk continuous_id)
  · apply iff_test ((joint_def H e he).test one_pos (u := fun _ ↦ y)
      (fun j ↦ Formula.const (y j)) (coord 0))
    intro i
    constructor
    · exact fun h ↦ ⟨i 0,h.2,by ext j; rw [Fin.fin_one_eq_zero j]; rfl⟩
    · rintro ⟨s,hs,rfl⟩
      exact ⟨hy,hs⟩

/-- Lemma 5.16 (lem:cap-hessian, eq:cap-finite-fibers). Definable
family of interior boundary points, with finite fibers by o-minimality. -/
theorem boundaries :
    ∃ E : Point n → Set ℝ, ScalarFamily S E ∧ (∀ y, (E y).Finite) ∧
      ∀ y ∈ O, E y = frontier (V 1 y) ∩ Ioo 0 ρ := by
  let A := fun y ↦ {s : ℝ | y ∈ O ∧ s ∈ V 1 y}
  have ha : ScalarFamily S A := joint_def H 1 (Or.inr rfl)
  refine ⟨fun y ↦ frontier (A y) ∩ Ioo 0 ρ,?_,fun y ↦ (ha.fiber_frontier_finite y).inter_of_left _,
    fun y hy ↦ by simp [A,hy]⟩
  exact (ha.fiber_frontier.test (Nat.succ_pos m) (first m 1) (coord (Fin.last m))).conj
    ((coord (Fin.last m)).inSet S (convex_Ioo _ _))

#print axioms joint_def
#print axioms fibers
#print axioms boundaries

end DefinableGradient.Cap.Boundary
