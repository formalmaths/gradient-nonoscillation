module

public import DefinableGradient.CoverSectionChoice
public import DefinableGradient.GenericSmooth
public import DefinableGradient.DistanceTests

/-! # One-dimensional fibers with a vector of parameters -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Cover

open Formula OMinimal Minimum
variable {m k : ℕ} {S : OMinimal} {B : Point m → Set ℝ}

/-- Lemma 2.37 (pre:cover). Definability of a family of subsets of the line. -/
def ScalarFamily (S : OMinimal) (B : Point m → Set ℝ) : Prop :=
  S.DefSet {z : Point (m + 1) | z (Fin.last m) ∈ B (fstCoord m 1 z)}

/-- Lemma 2.37 (pre:cover). Substitute a tuple and a scalar in an incidence test. -/
theorem ScalarFamily.test (hd : ScalarFamily S B) (hk : 0 < k)
    {u : Point k → Point m} {v : Point k → ℝ} (hu : Tuple u) (hv : Term v) :
    Test S (fun z ↦ v z ∈ B (u z)) := by
  have h := (hu.cat hv.single).mem hk (Nat.succ_pos m) hd
  apply iff_test h
  intro z
  change concatenate (u z) (singletonCoord (v z)) (Fin.last m) ∈
    B (fstCoord m 1 (concatenate (u z) (singletonCoord (v z)))) ↔ _
  rw [fstCoord_concat]
  have he : concatenate (u z) (singletonCoord (v z)) (Fin.last m) = v z :=
    Fin.append_right _ (singletonCoord (v z)).ofLp 0
  rw [he]

#print axioms ScalarFamily
#print axioms ScalarFamily.test

end DefinableGradient.Cover
