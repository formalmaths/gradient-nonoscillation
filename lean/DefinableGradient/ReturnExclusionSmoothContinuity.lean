module

public import DefinableGradient.ReturnExclusionSmoothLine
public import DefinableGradient.InverseGraph

/-! # First-order continuity on a parameterized Euclidean ball -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

namespace Smooth
variable {𝓢 : OMinimal} {p m k n : ℕ}

/-- Proposition 6.8 (prop:return, eq:return-balls). Quantify a
definable predicate over the points of an open ball in one fiber. -/
theorem throughout {P : Point p → Point m → Prop} (hm : 0 < m)
    (hP : ∀ {k : ℕ} {b : Point k → Point p} {y : Point k → Point m},
      0 < k → Tuple b → Tuple y → Test 𝓢 (fun z ↦ P (b z) (y z)))
    {a : Point n → Point p} {x : Point n → Point m}
    {r : Point n → ℝ} (hn : 0 < n) (ha : Tuple a) (hx : Tuple x) (hr : Term r) :
    Test 𝓢 (fun z ↦ ∀ y ∈ Metric.ball (x z) (r z), P (a z) y) := by
  apply all_points hn hm
  have h : Test 𝓢 (fun z ↦ Formula.last n m z ∈
      Metric.ball (x (fstCoord n m z)) (r (fstCoord n m z))) := by
    simpa only [Metric.mem_ball,dist_eq_norm] using
      InverseGraph.norm_lt_test (hr.lift m) ((second n m).sub (hx.lift m)) 𝓢
  exact both h (hP (Nat.add_pos_right _ hm) (ha.lift m) (second n m))

/-- Proposition 6.8 (prop:return, eq:return-smooth-domain). The
epsilon-delta test varies the energy and base coordinates while
holding the cap parameter fixed. -/
theorem continuous_test {f : Point (p + m) → ℝ} (hm : 0 < m) (hf : 𝓢.DefScalar univ f)
    {a : Point n → Point p} {x : Point n → Point m}
    (hn : 0 < n) (ha : Tuple a) (hx : Tuple x) :
    Test 𝓢 (fun z ↦ ContinuousAt (fun y ↦ f (concatenate (a z) y)) (x z)) := by
  have hd := Nat.add_pos_right p hm
  have ht : Test 𝓢 (fun z ↦ ∃ u : ℝ, (concatenate (a z) (x z) ∈ univ ∧
      u = f (concatenate (a z) (x z))) ∧ ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ y : Point m, ∀ v : ℝ,
      (concatenate (a z) y ∈ univ ∧ v = f (concatenate (a z) y)) →
        ‖y - x z‖^2 < δ^2 → (v - u)^2 < ε^2) := by
    apply exists_real hn
    apply Test.conj (scalar hf (Nat.succ_pos _) hd ((ha.cat hx).lift 1) (second n 1 0))
    apply all_reals (Nat.succ_pos _)
    apply both ((Formula.const 0).lt (second (n+1) 1 0) 𝓢)
    apply exists_real (Nat.succ_pos _)
    apply Test.conj ((Formula.const 0).lt (second (n+1+1) 1 0) 𝓢)
    apply all_points (Nat.succ_pos _) hm
    apply all_reals (Nat.add_pos_right _ hm)
    have hy := (second (n+1+1+1) m).lift 1
    have hv := second (n+1+1+1+m) 1 0
    have hx' := ((((hx.lift 1).lift 1).lift 1).lift m).lift 1
    have ha' := ((((ha.lift 1).lift 1).lift 1).lift m).lift 1
    have hu := ((((second n 1 0).lift 1).lift 1).lift m).lift 1
    have he := (((second (n+1) 1 0).lift 1).lift m).lift 1
    have hδ := ((second (n+1+1) 1 0).lift m).lift 1
    exact both (scalar hf (Nat.succ_pos _) hd (ha'.cat hy) hv)
      (both ((hy.sub hx').sq.lt hδ.sq 𝓢) ((hv.sub hu).sq.lt he.sq 𝓢))
  apply iff_test ht
  intro z
  constructor
  · rintro ⟨_,⟨_,rfl⟩,h⟩
    apply Metric.continuousAt_iff.mpr
    intro ε he
    obtain ⟨δ,hδ,ht'⟩ := h ε he
    refine ⟨δ,hδ,fun {y} hy ↦ ?_⟩
    rw [dist_eq_norm] at hy
    rw [Real.dist_eq]
    exact (sq_lt_sq.mp (ht' y _ ⟨mem_univ _,rfl⟩
      ((sq_lt_sq₀ (norm_nonneg _) hδ.le).mpr hy))).trans_eq (abs_of_pos he)
  · intro h
    refine ⟨_,⟨mem_univ _,rfl⟩,?_⟩
    intro ε he
    obtain ⟨δ,hδ,h'⟩ := Metric.continuousAt_iff.mp h ε he
    refine ⟨δ,hδ,?_⟩
    rintro y _ ⟨_,rfl⟩ hy
    rw [sq_lt_sq,abs_of_pos he,← Real.dist_eq]
    exact h' (by rw [dist_eq_norm]; exact (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp hy)

#print axioms throughout
#print axioms continuous_test

end DefinableGradient.Polar.Exclusion.Smooth
