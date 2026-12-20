module

public import DefinableGradient.PolarTestGraphs
public import DefinableGradient.BlockRestrict
public import DefinableGradient.BandCellsStripDef
public import DefinableGradient.BandCellsSmoothStack
public import DefinableGradient.BandCellsStripTopology
public import DefinableGradient.BandCellsBounded
public import DefinableGradient.WidthCells

/-! # The positive cylinder and the base partition -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.PolarTests
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits FrameWeighted

variable (C : Data) {W O : Set (Point C.m)} {a : Point C.m → ℝ}
    {R p τ : ℝ} {t : ℝ} {b : Point C.m}

open ScalarCounts Levels.BandCells
variable {E : Set (Point (C.m + 1))}

/-- Lemma 4.4 (lem:polar-type). The positive cylinder in the chosen
order of coordinates, also when the base has dimension zero. -/
theorem domain_data : IsOpen C.polarDomain ∧ C.S.DefSet C.polarDomain := by
  have hp : Continuous (fstCoord C.m 1) := (splitHomeo C.m).symm.continuous.fst
  have ht : Continuous (fun z : Point (C.m + 1) ↦ z (Fin.last C.m)) :=
    (splitHomeo C.m).symm.continuous.snd
  exact ⟨(C.base.1.preimage hp).inter (isOpen_Ioi.preimage ht),
    (BlockRanks.ReducedChart.tuple_mem (first C.m 1) C.base.2).conj
      ((Formula.const 0).lt (coord (Fin.last C.m)) C.S)⟩

/-- Lemma 4.4 (lem:polar-type). A positive point of a cylinder. -/
theorem point_mem (x : Point C.m) (r : ℝ) :
    concatenate x (singletonCoord r) ∈ C.polarDomain ↔ x ∈ C.U ∧ 0 < r := by
  have he : concatenate x (singletonCoord r) (Fin.last C.m) = r := Fin.append_right _ _ (0 : Fin 1)
  simp only [Data.polarDomain,mem_ofPred_eq,fstCoord_concat,he]

/-- Lemma 4.4 (lem:polar-type, eq:polar-cylinders). Decompose over
the base, including the stack over the unique point when m = 0. -/
theorem polar_stacks {m : ℕ} {S : OMinimal} {U : Set (Point m)}
    {A : Bool → Set (Point (m + 1))} (hu : S.DefSet U) (hne : U.Nonempty)
    (ha : ∀ i, S.DefSet (A i)) :
    ∃ F : Set (Set (Point m)), F.Finite ∧ IsPartition U F ∧
      ∀ V ∈ F, S.DefSet V ∧ ∃ (q : ℕ) (h : Fin q → Point m → ℝ),
        (∀ i, S.DefScalar univ (h i)) ∧ (∀ i, ContDiffOn ℝ 2 (h i) V) ∧
        (∀ x ∈ V, StrictMono (fun i ↦ h i x)) ∧ ∀ i, StackCompatible V h (A i) := by
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · obtain ⟨q,h,hd,hs,ho,hc⟩ := point_stack ha
    rw [hne.eq_univ]
    refine ⟨{univ},finite_singleton _,⟨?_,?_⟩,?_⟩
    · simp
    · intro x _
      exact ⟨univ,⟨rfl,mem_univ _⟩,fun _ hy ↦ hy.1⟩
    · rintro V (rfl : V = univ)
      exact ⟨S.all_zero _,q,h,hd,hs,fun x _ ↦ ho x,hc⟩
  exact regular_stacks hm hu ha

#print axioms domain_data
#print axioms point_mem
#print axioms polar_stacks

end DefinableGradient.Excursions.PolarTests
