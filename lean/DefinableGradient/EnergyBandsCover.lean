module

public import DefinableGradient.EnergyBandsDecode

/-! # Ordered bands of attained levels and the exceptional graphs -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.EnergyBands
open Matrix OMinimal Formula Minimum NormalChart BandCells

variable (C : Profile) {V : Set (Point C.m)} {a c : Point C.m → ℝ}
  {l u : Point C.m → Point C.k} {ε : Point C.k} {B : Set (Point C.m × ℝ)}

/-- Lemma 3.25 (lem:bands, eq:band-cover).
Apply Lemma 3.24 to the prescribed singleton, attained levels, selected
triple, and initial component. Retain the exact signs and both limits. -/
theorem band_cover :
    ∃ F : Set (Set (Point C.m)), F.Finite ∧
      dimension (C.U \ ⋃₀ F) < (C.m.val : EReal) ∧ F.Pairwise Disjoint ∧
      ∀ V ∈ F, V ⊆ C.U ∧ IsOpen V ∧ C.S.DefSet V ∧
      ∃ (r s : ℕ) (a c : Fin r → Point C.m → ℝ) (g : Fin s → Point C.m → ℝ)
        (ε : Fin r → Point C.k) (l u : Fin r → Point C.m → Point C.k),
        (∀ i j, IsSign (ε i j)) ∧
        (∀ i, ContDiffOn ℝ 2 (a i) V ∧ C.S.DefScalar V (a i)) ∧
        (∀ i, ContDiffOn ℝ 2 (c i) V ∧ C.S.DefScalar V (c i)) ∧
        (∀ j, ContDiffOn ℝ 2 (g j) V ∧ C.S.DefScalar V (g j)) ∧
        (∀ i, ContDiffOn ℝ 2 (l i) V ∧ C.S.DefMap V (l i)) ∧
        (∀ i, ContDiffOn ℝ 2 (u i) V ∧ C.S.DefMap V (u i)) ∧
        (∀ y ∈ V, Pieces {E | (y,E) ∈ C.E} (fun i ↦ a i y) (fun i ↦ c i y) (fun j ↦ g j y)) ∧
        (∀ j, ContDiffOn ℝ 2 (fun y ↦ C.f (y,g j y)) V) ∧
        ∀ i, (∃ B ⊆ C.E, IsOpen B ∧ C.S.DefSet (Cap.pair '' B) ∧
          B = {z | z.1 ∈ V ∧ z.2 ∈ Ioo (a i z.1) (c i z.1)} ∧ ContDiffOn ℝ 2 C.f B) ∧
          ∀ y ∈ V, let w := fun v ↦ C.σ (y,v)
          (∀ E ∈ Ioo (a i y) (c i y), ⟪ε i, deriv w E⟫ =
            ∑ j, |deriv (fun x ↦ w x j) E|) ∧
          Tendsto (fun x ↦ ‖w x - l i y‖) (𝓝[>] (a i y)) (𝓝 0) ∧
          Tendsto (fun x ↦ ‖w x - u i y‖) (𝓝[<] (c i y)) (𝓝 0) := by
  obtain ⟨hs,hD,hbd⟩ := domain C
  obtain ⟨G,hG,hp,hd,h⟩ := band_cells_original C.S 1 C.m C.k (size C)
    (Nat.le_add_right _ _) parameter C.U (parameter_def _) C.base.1 C.base.2
    (parameter ×ˢ C.E) hs hD (data C) (fun z ↦ C.σ z.2) (data_def C)
    (initial C) (initial_bound C) hbd
  obtain ⟨hf,hsmall,hpair⟩ := zero_slices C hG hp (hd 0 rfl)
  refine ⟨_,hf,hsmall,hpair,?_⟩
  rintro _ ⟨W,hw,rfl⟩
  obtain ⟨_,hwdef,r,s,ε,a,c,g,l,u,hε,ha,hc,hg,hl,hu,ht⟩ := h W hw
  obtain ⟨ho,hac,hcc,hgc,hlc,huc,hps,hgr,hb⟩ := ht 0 rfl
  have hV := slice_def (p := 1) C.base.2 hwdef 0
  let V := slice (p := 1) C.U W 0
  have he (y) (hy : y ∈ V) : Pieces {E | (y,E) ∈ C.E}
      (a (0,y)).ofLp (c (0,y)).ofLp (g (0,y)).ofLp := by
    have hx : {E | ((0 : Point 1),y,E) ∈ parameter ×ˢ C.E} = {E | (y,E) ∈ C.E} :=
      Set.ext fun _ ↦ ⟨And.right,fun hw ↦ ⟨rfl,hw⟩⟩
    rw [← hx]
    exact hps y hy
  refine ⟨fun _ hy ↦ hy.1,ho,hV,r,s,fun i y ↦ a (0,y) i,fun i y ↦ c (0,y) i,
    fun j y ↦ g (0,y) j,ε,fun i y ↦ l (0,y) i,fun i y ↦ u (0,y) i,hε,?_,?_,?_,?_,?_,he,?_,?_⟩
  · exact fun i ↦ ⟨contDiffOn_euclidean.mp hac i,
      RankAux.coord_def C.m.pos (Nat.zero_lt_of_lt i.isLt) (slice_map C ha) i⟩
  · exact fun i ↦ ⟨contDiffOn_euclidean.mp hcc i,
      RankAux.coord_def C.m.pos (Nat.zero_lt_of_lt i.isLt) (slice_map C hc) i⟩
  · exact fun j ↦ ⟨contDiffOn_euclidean.mp hgc j,
      RankAux.coord_def C.m.pos (Nat.zero_lt_of_lt j.isLt) (slice_map C hg) j⟩
  · exact fun i ↦ ⟨contDiffOn_pi.mp hlc i,trace_row C hV (h := fun y ↦ l (0,y))
      (slice_map C hl) i⟩
  · exact fun i ↦ ⟨contDiffOn_pi.mp huc i,trace_row C hV (h := fun y ↦ u (0,y))
      (slice_map C hu) i⟩
  · exact fun j ↦ triple_regular C (z := fun y ↦ (y,g (0,y) j)) (hgr j)
  · intro i
    obtain ⟨⟨B,_,ho,hB,heq,hf⟩,hi⟩ := hb i
    refine ⟨⟨B,?_,ho,hB,heq,triple_regular C (z := id) hf⟩,hi⟩
    rintro ⟨y,v⟩ hv
    rw [heq] at hv
    change v ∈ {E | (y,E) ∈ C.E}
    rw [(he y hv.1).2.2.2.2]
    exact Or.inl (mem_iUnion.mpr ⟨i,hv.2⟩)

#print axioms band_cover

end DefinableGradient.Levels.EnergyBands
