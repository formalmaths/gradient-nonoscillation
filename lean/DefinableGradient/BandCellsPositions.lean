module

public import DefinableGradient.BandCellsSmoothStack

/-! # Disjointness and coverage of all cells of an ordered stack -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart Cover

open ScalarCounts Blocks

variable {S : OMinimal} {d q : ℕ} {ι : Type} [Finite ι]
  {U : Set (Point d)} {A : ι → Set (Point (d + 1))} {h : Fin q → Point d → ℝ}

/-- Lemma 3.24 (lem:band-cells). Membership in the section of a stack
expressed in the coordinates given by the last-coordinate homeomorphism. -/
theorem in_section {z : Point (d + 1)} {i : Fin q} :
    z ∈ stackSection U h i ↔ fstCoord d 1 z ∈ U ∧
      z (Fin.last d) = h i (fstCoord d 1 z) := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [fstCoord_concat]
    exact ⟨hx,Fin.append_right _ _ (0 : Fin 1)⟩
  · rintro ⟨hx,he⟩
    exact ⟨_,hx,by dsimp only; rw [← he]; exact (splitHomeo d).apply_symm_apply z⟩

/-- Lemma 3.24 (lem:band-cells). Membership in a band, with either
end possibly infinite. -/
theorem in_strip {z : Point (d + 1)} {k : Fin (q + 1)} :
    z ∈ stackBand U h k ↔ fstCoord d 1 z ∈ U ∧
      InBand h k (fstCoord d 1 z) (z (Fin.last d)) := by
  constructor
  · rintro ⟨x,hx,t,ht,rfl⟩
    have he : concatenate x (singletonCoord t) (Fin.last d) = t :=
      Fin.append_right _ _ (0 : Fin 1)
    rw [fstCoord_concat,he]
    exact ⟨hx,ht⟩
  · exact fun hz ↦ ⟨_,hz.1,_,hz.2,((splitHomeo d).apply_symm_apply z).symm⟩

/-- Lemma 3.24 (lem:band-cells). No height lies in two distinct open
intervals of the ordered stack. -/
theorem cut_unique {x : Point d} {v : ℝ} {k l : Fin (q + 1)}
    (ho : StrictMono (fun i ↦ h i x)) (hk : InBand h k x v) (hl : InBand h l x v) :
    k = l := by
  have hn (a b : Fin (q + 1)) (ha : InBand h a x v) (hb : InBand h b x v)
      (hlt : a < b) : False := by
    let i : Fin q := ⟨a.val,by omega⟩
    let j : Fin q := ⟨b.val - 1,by omega⟩
    exact (ha.2 i rfl).not_ge ((ho.monotone (show i ≤ j by
      change a.val ≤ b.val - 1; omega)).trans (hb.1 j (by dsimp [j]; omega)).le)
  exact le_antisymm (le_of_not_gt (hn l k hl hk)) (le_of_not_gt (hn k l hk hl))
    
/-- Lemma 3.24 (lem:band-cells). The sections and open bands form a
finite partition of the cylinder, including the stack without sections. -/
theorem stack_cells (ho : ∀ x ∈ U, StrictMono (fun i ↦ h i x)) :
    ∃ F : Set (Set (Point (d + 1))), F.Finite ∧ IsPartition (fstCoord d 1 ⁻¹' U) F ∧
      ∀ W ∈ F, (∃ i, W = stackSection U h i) ∨ ∃ k, W = stackBand U h k := by
  let C := Sum.elim (stackSection U h) (stackBand U h)
  let F := C '' {i | (C i).Nonempty}
  refine ⟨F,(Set.toFinite _).image _,⟨?_,?_⟩,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    refine ⟨?_,hi⟩
    cases i with
    | inl i => exact fun _ hz ↦ (in_section.mp hz).1
    | inr k => exact fun _ hz ↦ (in_strip.mp hz).1
  · intro z hz
    have hmono := ho _ hz
    have hex : ∃ i, z ∈ C i := by
      rcases section_or_cut (h := h) _ (z (Fin.last d)) hmono with ⟨i,hi⟩|⟨k,hl,hr⟩
      · exact ⟨.inl i,in_section.mpr ⟨hz,hi⟩⟩
      · exact ⟨.inr k,in_strip.mpr ⟨hz,fun i hi ↦ hl i (by omega),fun i hi ↦ hr i hi.ge⟩⟩
    obtain ⟨i,hi⟩ := hex
    refine ⟨C i,⟨⟨i,⟨z,hi⟩,rfl⟩,hi⟩,?_⟩
    rintro _ ⟨⟨j,_,rfl⟩,hj⟩
    apply congrArg C
    rcases j with j|j <;> rcases i with i|i
    · exact congrArg Sum.inl (hmono.injective
        ((in_section.mp hj).2.symm.trans (in_section.mp hi).2))
    · exact (in_band_ne_height hmono (in_strip.mp hi).2 j (in_section.mp hj).2.symm).elim
    · exact (in_band_ne_height hmono (in_strip.mp hj).2 i (in_section.mp hi).2.symm).elim
    · exact congrArg Sum.inr (cut_unique hmono (in_strip.mp hj).2 (in_strip.mp hi).2)
  · rintro _ ⟨i|k,_,rfl⟩
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨k,rfl⟩

#print axioms in_section
#print axioms in_strip
#print axioms cut_unique
#print axioms stack_cells

end DefinableGradient.Levels.BandCells
