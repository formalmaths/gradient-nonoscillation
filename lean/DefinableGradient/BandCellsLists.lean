module

public import DefinableGradient.BandCellsIncluded

/-! # Apply the smooth decomposition to the original comparison sets -/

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

/-- Lemma 3.24 (lem:band-cells, eq:parameter-cylinders, eq:parameter-fibres).
Take the first decomposition for L, f and all of the specified comparison
sets. Enumerate precisely the included bands and graphs on each base cell. -/
theorem energy_lists (hkn : k.val ≤ n.val)
    (ht : S.DefSet T) (hu : S.DefSet U) (hL : S.DefSet (external '' L))
    (hf : S.DefSet ((fun z ↦ concatenate (external z) (f z)) '' L))
    (hb : ∀ z ∈ L, ∀ i, b z i = f z (Fin.castLE hkn i))
    (hbounded : ∀ t ∈ T, ∀ y ∈ U, Bornology.IsBounded {v | (t,y,v) ∈ L}) :
    ∃ F : Set (Set (Point (p.val + m.val))), F.Finite ∧ IsPartition (joint '' (T ×ˢ U)) F ∧
      ∀ V ∈ F, S.DefSet V ∧ Cylinder S V ∧
      ∃ (r s : ℕ) (a c : Fin r → Point (p.val + m.val) → ℝ)
        (g : Fin s → Point (p.val + m.val) → ℝ),
      (∀ i, S.DefScalar univ (a i) ∧ ContDiffOn ℝ 2 (a i) V) ∧
      (∀ i, S.DefScalar univ (c i) ∧ ContDiffOn ℝ 2 (c i) V) ∧
      (∀ j, S.DefScalar univ (g j) ∧ ContDiffOn ℝ 2 (g j) V) ∧
      (∀ x ∈ V, Pieces {v | (fstCoord p m x, last p m x, v) ∈ L}
        (fun i ↦ a i x) (fun i ↦ c i x) (fun j ↦ g j x)) ∧
      (∀ j, ∃ B, ContDiffOn ℝ 2 f B ∧ ∀ x ∈ V, (fstCoord p m x, last p m x, g j x) ∈ B) ∧
      ∀ i, ∃ B, B ⊆ L ∧ (∀ ν, B ⊆ P L b ν ∨ Disjoint B (P L b ν)) ∧
        S.DefSet (external '' B) ∧ ContDiffOn ℝ 2 f B ∧
        ∀ x ∈ V, ∀ v, (fstCoord p m x, last p m x, v) ∈ B ↔ v ∈ Ioo (a i x) (c i x) := by
  have hd := Nat.add_pos_left p.pos m.val
  obtain ⟨F,hF,hp,h⟩ := energy_stacks hd n.pos (base_def ht hu)
    (A := fun ν ↦ (external (p := p.val) (m := m.val)) '' P L b ν)
    (D := (external (p := p.val) (m := m.val)) '' L)
    (P_def hkn hf hb) hL (map_external hf)
  refine ⟨F,hF,hp,?_⟩
  intro V hv
  obtain ⟨hw,hc,q,h,hh,hr,ho,hA,hP,hg,hs⟩ := h V hv
  obtain ⟨hsub,hne⟩ := hp.1 V hv
  have hbd (x) (hx : x ∈ V) : Bornology.IsBounded
      {v | concatenate x (singletonCoord v) ∈ (external (p := p.val) (m := m.val)) '' L} := by
    rw [ext_fiber L x]
    exact hbounded _ (in_base (hsub hx)).1 _ (in_base (hsub hx)).2
  obtain ⟨r,s,a,c,g,e,hi,hpieces⟩ := selected_pieces hne hbd ho hA
  have he (x) (hx : x ∈ V) := hpieces x hx
  simp only [ext_fiber] at he
  refine ⟨hw,hc,r,s,fun i ↦ h (a i),fun i ↦ h (c i),fun j ↦ h (g j),
    fun i ↦ ⟨hh _,hr _⟩,fun i ↦ ⟨hh _,hr _⟩,fun j ↦ ⟨hh _,hr _⟩,he,?_,?_⟩
  · intro j
    apply included_section (hg (g j))
    intro x hx
    change h (g j) x ∈ {v | (fstCoord p m x,last p m x,v) ∈ L}
    rw [(he x hx).2.2.2.2]
    exact Or.inr (mem_range_self j)
  · intro i
    apply included_strip hw hne hh hP (hs (e i)) (hi i)
    intro x hx v hv
    change v ∈ {v | (fstCoord p m x,last p m x,v) ∈ L}
    rw [(he x hx).2.2.2.2]
    exact Or.inl (mem_iUnion.mpr ⟨i,hv⟩)

#print axioms energy_lists

end DefinableGradient.Levels.BandCells
