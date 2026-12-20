module

public import DefinableGradient.BandCellsExternal

/-! # Included cylindrical bands and sections in the original variables -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart Cover

open ScalarCounts Blocks
variable {S : OMinimal} {p m k n : ℕ+} {L : Set (Point p × Point m × ℝ)}
  {f : Point p × Point m × ℝ → Point n} {b : Point p × Point m × ℝ → Point k}
  {T : Set (Point p)} {U : Set (Point m)} {V : Set (Point (p.val + m.val))}

variable {q : ℕ} {h : Fin q → Point (p.val + m.val) → ℝ}

/-- Lemma 3.24 (lem:band-cells, it:parameter-graph). The selected
graph lies in L, hence its restriction of f is C². -/
theorem included_section {j : Fin q}
    (hs : stackSection V h j ⊆ (external (p := p.val) (m := m.val)) '' L →
      ContDiffOn ℝ 2 (f ∘ unpackExt) (stackSection V h j))
    (he : ∀ x ∈ V, (fstCoord p m x, last p m x, h j x) ∈ L) :
    ∃ B : Set (Point p × Point m × ℝ), ContDiffOn ℝ 2 f B ∧
      ∀ x ∈ V, (fstCoord p m x, last p m x, h j x) ∈ B := by
  have hsub : stackSection V h j ⊆ (external (p := p.val) (m := m.val)) '' L := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,he x hx,ext_height (p := p) (m := m) x _⟩
  refine ⟨_,smooth_external (hs hsub),?_⟩
  intro x hx
  rw [mem_preimage,ext_height]
  exact ⟨x,hx,rfl⟩

/-- Lemma 3.24 (lem:band-cells, eq:parameter-cylinders). Pull the
entire included band back to the manuscript coordinates and transport
every sign incidence. -/
theorem included_strip (hv : S.DefSet V) (hne : V.Nonempty)
    (hh : ∀ i, S.DefScalar univ (h i)) {i : Fin (q + 1)}
    (hc : ∀ ν, StackCompatible V h ((external (p := p.val) (m := m.val)) '' P L b ν))
    (hs : stackBand V h i ⊆ (external (p := p.val) (m := m.val)) '' L →
      ContDiffOn ℝ 2 (f ∘ unpackExt) (stackBand V h i))
    {a c : Point (p.val + m.val) → ℝ}
    (hi : ∀ x v, InBand h i x v ↔ v ∈ Ioo (a x) (c x))
    (he : ∀ x ∈ V, ∀ v ∈ Ioo (a x) (c x), (fstCoord p m x, last p m x, v) ∈ L) :
    ∃ B : Set (Point p × Point m × ℝ), B ⊆ L ∧ (∀ ν, B ⊆ P L b ν ∨ Disjoint B (P L b ν)) ∧
      S.DefSet ((external (p := p.val) (m := m.val)) '' B) ∧ ContDiffOn ℝ 2 f B ∧
      ∀ x ∈ V, ∀ v, (fstCoord p m x, last p m x, v) ∈ B ↔ v ∈ Ioo (a x) (c x) := by
  let C := stackBand V h i
  let B := (external (p := p.val) (m := m.val)) ⁻¹' C
  have hsub : C ⊆ (external (p := p.val) (m := m.val)) '' L := by
    rintro _ ⟨x,hx,v,hv,rfl⟩
    exact ⟨_,he x hx v ((hi x v).mp hv),ext_height (p := p) (m := m) x v⟩
  have pull {D : Set (Point p × Point m × ℝ)} (hd : C ⊆ (external (p := p.val) (m := m.val)) '' D) :
      B ⊆ D := by
    intro z hz
    obtain ⟨w,hw,heq⟩ := hd hz
    have he' := congrArg (unpackExt (p := p.val) (m := m.val)) heq
    rw [read_ext,read_ext] at he'
    exact he' ▸ hw
  refine ⟨B,pull hsub,?_,?_,smooth_external (hs hsub),?_⟩
  · intro ν
    rcases (hc ν).2 i with ha|ha
    · exact Or.inl (pull ha)
    · exact Or.inr (disjoint_left.mpr fun _ hx hy ↦ disjoint_left.mp ha hx (mem_image_of_mem _ hy))
  · have surj : Function.Surjective (external (p := p.val) (m := m.val)) :=
      fun x ↦ ⟨_,ext_read x⟩
    rw [show (external (p := p.val) (m := m.val)) '' B = C from image_preimage_eq C surj]
    exact strip_def hv hne hh i
  · intro x hx v
    have e : concatenate x (singletonCoord v) (Fin.last (p.val + m.val)) = v :=
      Fin.append_right _ _ (0 : Fin 1)
    rw [mem_preimage,ext_height]
    change _ ∈ stackBand V h i ↔ _
    rw [in_strip,fstCoord_concat,e,and_iff_right hx,hi]

#print axioms included_section
#print axioms included_strip

end DefinableGradient.Levels.BandCells
