module

public import DefinableGradient.CoverUniform
public import DefinableGradient.CoverSeparated

/-! # Definable finite families of endpoints in vertical slices -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Cover
open Formula Minimum OMinimal
variable {S : OMinimal} {m : ℕ} {B : Point m → Set ℝ}

/-- Lemma 2.37 (pre:cover), the closure of each fiber is given by the
one-dimensional metric test with no movement of the base parameter. -/
theorem ScalarFamily.fiber_closure (hd : ScalarFamily S B) :
    ScalarFamily S (fun x ↦ closure (B x)) := by
  change Test S (fun z : Point (m + 1) ↦ z (Fin.last m) ∈ closure (B (fstCoord m 1 z)))
  simp only [Metric.mem_closure_iff, Real.dist_eq, abs_lt]
  apply all_reals (Nat.succ_pos m)
  have hr := second (m + 1) 1 0
  apply both ((Formula.const 0).lt hr S)
  apply exists_real (Nat.succ_pos _)
  have hu := second (m + 1 + 1) 1 0
  have ht := ((coord (Fin.last m)).lift 1).lift 1
  apply Test.conj (hd.test (Nat.succ_pos _) (((first m 1).lift 1).lift 1) hu)
  apply iff_test ((((Formula.const 0).sub (hr.lift 1)).lt (ht.sub hu) S).conj
    ((ht.sub hu).lt (hr.lift 1) S))
  intro z
  simp only [zero_sub]

/-- Lemma 2.37 (pre:cover), all vertical frontiers form a definable family. -/
theorem ScalarFamily.fiber_frontier (hd : ScalarFamily S B) :
    ScalarFamily S (fun x ↦ frontier (B x)) := by
  have h : ScalarFamily S (fun x ↦ (B x)ᶜ) := S.complement hd
  simp only [frontier_eq_closure_inter_closure]
  exact Test.conj hd.fiber_closure h.fiber_closure

/-- Lemma 2.37 (pre:cover), o-minimality gives finite frontiers of all
vertical fibers independently of the number of their components. -/
theorem ScalarFamily.fiber_frontier_finite (hd : ScalarFamily S B) (x : Point m) :
    (frontier (B x)).Finite := by
  have ha : S.DefSet {z : Point 1 | z 0 ∈ B x} :=
    hd.test one_pos (u := fun _ ↦ x) (fun i ↦ Formula.const (x i)) (coord 0)
  have hc : Continuous singletonCoord := by unfold singletonCoord; fun_prop
  exact (line_frontier ha).subset (hc.frontier_preimage_subset {z : Point 1 | z 0 ∈ B x})

#print axioms ScalarFamily.fiber_closure
#print axioms ScalarFamily.fiber_frontier
#print axioms ScalarFamily.fiber_frontier_finite

end DefinableGradient.Cover
