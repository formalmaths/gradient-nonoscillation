module

public import DefinableGradient.WorkOrderPacket

/-! # Convergence of the positions and the square-root coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Comparison) {V W : Set (Point C.m)} {M : ℝ} {r s : ℕ}

variable {p : ℕ+} {ρ : Point C.m → Point p}

/-- Theorem 3.32 (nri:tilted:order), the limit ζ of the position
packet and one open member fixing the zero pattern of ρ−ζ. -/
theorem root_domain (hw : W ∈ C.T) (ho : IsOpen W)
    (hb : Bornology.IsBounded (ρ '' W)) (hd : C.S.DefMap W ρ) :
    ∃ ζ : Point p, FamilyLimit (n := 0) C.T W ρ ζ ∧ ∃ Y ∈ C.T, IsOpen Y ∧ Y ⊆ W ∧
    ∀ i, ((fun y ↦ ρ y i) '' Y = {ζ i}) ∨ ζ i ∉ (fun y ↦ ρ y i) '' Y := by
  obtain ⟨ζ,hζ⟩ := C.family.convergence (q := p) hw ρ hb hd
  let E := fun i ↦ {y ∈ W | ρ y i = ζ i}
  have h (i : Fin p) : ∃ D ∈ C.T, D ⊆ E i ∨ D ⊆ C.U \ E i := by
    have hE : C.S.DefSet (E i) := by
      have hh := RankAux.coord_def C.m.pos p.pos hd i
      apply iff_test (graph hh C.m.pos C.m.pos (Formula.identity _) (Formula.const (ζ i)).single)
      intro y
      exact ⟨fun ⟨hy,he⟩ ↦ ⟨hy,congrArg (fun z : Point 1 ↦ z 0) he.symm⟩,
        fun ⟨hy,he⟩ ↦ ⟨hy,congrArg singletonCoord he.symm⟩⟩
    rcases C.family.choice (E i) (fun _ hy ↦ (C.family.members _ hw).1 hy.1) hE with hi|hi
    · exact ⟨_,hi,Or.inl Subset.rfl⟩
    · exact ⟨_,hi,Or.inr Subset.rfl⟩
  choose A ha hA using h
  obtain ⟨Y,hY,hy,hs,hi⟩ := common C hw ho ha
  refine ⟨ζ,hζ,Y,hY,hy,hs,fun i ↦ ?_⟩
  rcases hA i with hl|hr
  · left
    obtain ⟨x,hx⟩ := C.family.member_nonempty hY
    refine Subset.antisymm (image_subset_iff.mpr (fun y h ↦ (hl (hi i h)).2))
      (singleton_subset_iff.mpr ⟨x,hx,(hl (hi i hx)).2⟩)
  · right
    rintro ⟨x,hx,he⟩
    exact (hr (hi i hx)).2 ⟨hs hx,he⟩

/-- Theorem 3.32 (nri:tilted:order, eq:root-row). The added
coordinates of j, before composing with the position packet. -/
def roots (ζ x : Point p) : Point p :=
  WithLp.toLp 2 (fun i ↦ Real.sqrt |x i - ζ i|)

/-- Theorem 3.32 (nri:tilted:order, eq:root-row).
Nonnegativity and a fourth-power identity define each coordinate. -/
theorem roots_def (S : OMinimal) (ζ : Point p) : S.DefMap univ (roots ζ) := by
  apply map_of_test
  have h (i : Fin p) : Test S (fun z : Point (p.val + p.val) ↦
      0 ≤ last p p z i ∧ ((last p p z i)^2)^2 = (fstCoord p p z i - ζ i)^2) :=
    ((Formula.const 0).le (second p p i) S).conj
      ((second p p i).sq.sq.eq ((first p p i).sub (Formula.const _)).sq S)
  apply iff_test (Test.all _ h)
  intro z
  constructor
  · intro hh
    refine ⟨mem_univ _,?_⟩
    ext i
    change last p p z i = Real.sqrt |fstCoord p p z i - ζ i|
    apply (sq_eq_sq₀ (hh i).1 (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (abs_nonneg _)]
    exact (sq_eq_sq₀ (sq_nonneg _) (abs_nonneg _)).mp (by rw [(hh i).2,sq_abs])
  · rintro ⟨_,he⟩ i
    rw [he]
    change 0 ≤ Real.sqrt |fstCoord p p z i - ζ i| ∧
      (Real.sqrt |fstCoord p p z i - ζ i| ^ 2) ^ 2 = _
    exact ⟨Real.sqrt_nonneg _,by rw [Real.sq_sqrt (abs_nonneg _),sq_abs]⟩

#print axioms root_domain
#print axioms roots
#print axioms roots_def

end DefinableGradient.Levels.WorkOrder
