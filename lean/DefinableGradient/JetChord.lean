module

public import DefinableGradient.JetDomain

/-! # Graph test for general scaled chords -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ProfileJet
open Matrix OMinimal Formula Minimum WithLp

variable (C : Disk)
variable {n : ℕ} {y u p : Point n → Point C.m} {r : Point n → ℝ}
    {z : Point n → Point C.k} {w : Point n → Point (dim C.m C.k)}

/-- Lemma 3.15(i) (lem:disk-jet), graph test for the independent jet
domain and scaled chord, with a positive width parameter. -/
theorem chord_test (hn : 0 < n) (hy : Tuple y) (hr : Term r)
    (hu : Tuple u) (hw : Tuple w) (p : Point n → Point C.m) (z : Point n → Point C.k) :
    Test C.S (fun x ↦ (y x, r x, p x, z x, u x) ∈ C.𝓥 ∧
      w x = C.𝓦 (y x, r x, p x, z x, u x)) := by
  let d := (dim C.m C.k).val
  have hd := (dim C.m C.k).pos
  have hP := (Barrier.NoReturn.position C.toNormal).2
  have htest : Test C.S (fun x ↦ ∃ a : Point d, (y x ∈ C.U ∧ a = C.P (y x)) ∧
      ∃ b : Point d, (u x ∈ C.U ∧ b = C.P (u x)) ∧ r x • w x = b - a) := by
    apply exists_point hn hd
    have h₁ := Nat.add_pos_left hn d
    apply (graph hP h₁ C.positiveDim (hy.lift d) (second _ d)).conj
    apply exists_point h₁ hd
    have h₂ := Nat.add_pos_left h₁ d
    apply (graph hP h₂ C.positiveDim ((hu.lift d).lift d) (second _ d)).conj
    apply Tuple.eq _ ((second _ d).sub ((second _ d).lift d))
    exact fun i ↦ ((hr.lift d).lift d).mul (((hw i).lift d).lift d)
  apply iff_test (((Formula.const 0).lt hr C.S).conj htest)
  intro x
  constructor
  · rintro ⟨hx,_,⟨hy',rfl⟩,_,⟨hu',rfl⟩,he⟩
    have hv : (y x,r x,p x,z x,u x) ∈ C.𝓥 := by
      rw [C.jetDomain]
      exact ⟨hy',hx,mem_univ _,mem_univ _,hu'⟩
    refine ⟨hv,?_⟩
    have h := (equations C hv).1
    dsimp only at h
    rw [h,← he,inv_smul_smul₀ hx.ne']
  · rintro ⟨hv,he⟩
    have h := (equations C hv).1
    rw [C.jetDomain] at hv
    have hx : 0 < r x := hv.2.1
    refine ⟨hx,_,⟨hv.1,rfl⟩,_,⟨hv.2.2.2.2,rfl⟩,?_⟩
    rw [he,h,smul_inv_smul₀ hx.ne']

#print axioms chord_test

end DefinableGradient.NormalChart.ProfileJet
