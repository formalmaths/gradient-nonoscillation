module

public import DefinableGradient.CapHessCoefficients

/-! # Definability of the sign conditions including the inverse metric -/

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
local notation "q" => (n.val * n.val)
open FrameCalc
variable {k : ℕ} {x : Point k → Point (n.val + 1)}
  {g a b : Point k → Point (n.val * n.val)}
include H

/-- Lemma 5.16 (lem:cap-hessian, eq:cap-sign-norms).
Insert the Hessian matrix, metric and its inverse from definable
graphs. Positive definiteness discharges the determinant condition. -/
theorem matrices (e : ℝ) :
    Test S (fun i : Point (m+1) ↦ i ∈ Endpoint.tube (j := n) O ρ ∧
      ∃ v, witness Y θ e (G (fstCoord m 1 i)) (G (fstCoord m 1 i))⁻¹ (B (readPair i))
        (μ (readPair i)) (ν (readPair i)) v) := by
  have ho := (H.family.members _ H.mem).2
  have hb := H.definableB
  rw [H.domain] at hb
  have hq := Nat.mul_pos n.pos n.pos
  let A := Endpoint.tube (j := n) O ρ
  have hB : S.DefMap A (fun i ↦ flatten (B (readPair i))) :=
    (Endpoint.packed (j := n) (l := ⟨q,hq⟩) ho hb).2
  have hG : S.DefMap O (fun y ↦ flatten (G y)) := H.definableG
  let y := fstCoord m 1
  have h : Test S (fun i : Point (m+1) ↦ ∃ g : Point q,
      (y i ∈ O ∧ g = flatten (G (y i))) ∧ ∃ a : Point q,
      ((unflat m m g).det ≠ 0 ∧ a = flatten (unflat m m g)⁻¹) ∧ ∃ b : Point q,
      (i ∈ A ∧ b = flatten (B (readPair i))) ∧ i ∈ A ∧
      ∃ v, witness Y θ e (unflat m m g) (unflat m m a) (unflat m m b)
        (μ (readPair i)) (ν (readPair i)) v) := by
    let l := m + 1
    have hl := Nat.succ_pos m
    have hl' := Nat.add_pos_left hl q
    have hl'' := Nat.add_pos_left hl' q
    apply exists_point hl hq
    refine (graph hG hl' n.pos ((first m 1).lift q) (second l q)).conj ?_
    apply exists_point hl' hq
    refine (ProfileJet.cramer_test S (Terms.unpack ((second l q).lift q))
      (second (l+q) q)).conj ?_
    apply exists_point hl'' hq
    have hx := ((first l q).lift q).lift q
    have hn := Nat.add_pos_left hl'' q
    exact (graph hB hn hl hx (second _ _)).conj (coefficients H e hn hx
      (((second l q).lift q).lift q) ((second (l+q) q).lift q) (second _ _))
  apply iff_test h
  intro i
  constructor
  · rintro ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨hi,rfl⟩,_,hv⟩
    simp only [unflat_flatten] at hv
    exact ⟨hi,hv⟩
  · rintro ⟨hi,hv⟩
    have hy : y i ∈ O := hi.1
    refine ⟨_,⟨hy,rfl⟩,_,⟨?_,rfl⟩,_,⟨hi,rfl⟩,hi,?_⟩
    · rw [unflat_flatten]
      exact (H.metric _ hy).2.det_pos.ne'
    · simp only [unflat_flatten]
      exact hv

#print axioms matrices

end DefinableGradient.Cap.Boundary
