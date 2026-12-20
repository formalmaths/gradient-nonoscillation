module

public import DefinableGradient.BandCellsOriginal

/-! # Specializing the external parameter to the singleton -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.EnergyBands
open Matrix OMinimal Formula Minimum NormalChart BandCells

variable (C : Profile) {V : Set (Point C.m)} {a c : Point C.m → ℝ}
  {l u : Point C.m → Point C.k} {ε : Point C.k} {B : Set (Point C.m × ℝ)}

/-- Lemma 3.25 (lem:bands, eq:band-cover). The single external
parameter is zero on the real line. -/
def parameter : Set (Point 1) := {0}

/-- Lemma 3.25 (lem:bands). The test t=0. -/
theorem parameter_def (S : OMinimal) : S.DefSet parameter := by
  have hz : Tuple (fun _ : Point 1 ↦ (0 : Point 1)) := fun _ ↦ Formula.const 0
  exact (Formula.identity 1).eq hz S

/-- Lemma 3.25 (lem:bands). The exact domain T × 𝓔 and the
boundedness of all its energy fibers follow from the attained levels. -/
theorem domain :
    parameter ×ˢ C.E ⊆ parameter ×ˢ C.U ×ˢ (univ : Set ℝ) ∧
    C.S.DefSet (external '' (parameter ×ˢ C.E)) ∧
    ∀ t ∈ parameter, ∀ y ∈ C.U, Bornology.IsBounded {v | (t,y,v) ∈ parameter ×ˢ C.E} := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨t,y,v⟩ ⟨ht,hv⟩
    rw [C.levels] at hv
    exact ⟨ht,hv.1,mem_univ _⟩
  · have he : external '' (parameter ×ˢ C.E) = joint '' (parameter ×ˢ (Cap.pair '' C.E)) := by
      ext x
      constructor
      · rintro ⟨⟨t,z⟩,⟨ht,hz⟩,rfl⟩
        exact ⟨(t,Cap.pair z),⟨ht,mem_image_of_mem _ hz⟩,rfl⟩
      · rintro ⟨⟨t,_⟩,⟨ht,⟨z,hz,rfl⟩⟩,rfl⟩
        exact ⟨(t,z),⟨ht,hz⟩,rfl⟩
    rw [he]
    exact base_def (p := 1) (m := ⟨C.m.val+1,Nat.succ_pos _⟩) (parameter_def _)
      (Choice.levels_def C.toLevel)
  · intro t _ y hy
    apply C.energy.2.1.subset
    rintro v ⟨_,hv⟩
    rw [C.levels] at hv
    obtain ⟨_,w,hw,he⟩ := hv
    change w ∈ C.fiber y at hw
    rw [C.fibers y hy] at hw
    have hdk := hw.2
    rw [C.restricted] at hdk
    exact ⟨(y,w),hdk.1,he⟩

/-- Lemma 3.25 (lem:bands). Encoding of (σ,q*,A*) for Lemma 3.24.
The dimension k+(m+k) respects the original order of components. -/
abbrev size : ℕ+ := ⟨Choice.size C.toLevel,Nat.add_pos_left C.k.pos _⟩

/-- Lemma 3.25 (lem:bands). Selection in the external parameter
coordinates of the preceding lemma. -/
def data (z : Point 1 × Point C.m × ℝ) : Point (size C) := triple (C.f z.2)

/-- Lemma 3.25 (lem:bands). The first k entries are exactly σ.
Boundedness uses the specified compact set K. -/
theorem initial :
    ∀ z ∈ parameter ×ˢ C.E, ∀ i, C.σ z.2 i = data C z (Fin.castLE
      (show C.k.val ≤ (size C).val from Nat.le_add_right _ _) i) := by
  intro z hz i
  rw [data,C.selected _ hz.2]
  exact (Fin.append_left _ _ i).symm

/-- Lemma 3.25 (lem:bands). The vector-valued initial block is bounded. -/
theorem initial_bound :
    Bornology.IsBounded ((fun z ↦ C.σ z.2) '' (parameter ×ˢ C.E)) := by
  apply C.compact.2.1.isBounded.subset
  rintro _ ⟨z,hz,rfl⟩
  exact C.definitions.2.2.2.1 hz.2

#print axioms parameter
#print axioms parameter_def
#print axioms domain
#print axioms size
#print axioms data
#print axioms initial
#print axioms initial_bound

end DefinableGradient.Levels.EnergyBands
