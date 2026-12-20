module

public import DefinableGradient.BandCellsTraceGraph

/-! # Definable traces on both sides of each energy interval -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart

variable {S : OMinimal} {p m k n : ℕ+} {L : Set (Point p × Point m × ℝ)}
  {f : Point p × Point m × ℝ → Point n} {b : Point p × Point m × ℝ → Point k}

/-- Lemma 3.24 (lem:band-cells, eq:parameter-increments), uniqueness
of limits identifies a trace graph with the graph of the endpoint map. -/
theorem trace_def (hkn : k.val ≤ n.val)
    (hf : S.DefSet ((fun z ↦ concatenate (external z) (f z)) '' L))
    (hb : ∀ z ∈ L, ∀ i, b z i = f z (Fin.castLE hkn i))
    {V : Set (Point (p.val + m.val))} {α β w : Point (p.val + m.val) → ℝ}
    (ha : S.DefScalar V α) (hc : S.DefScalar V β) (hw : S.DefScalar V w)
    (hL : ∀ x ∈ V, ∀ r ∈ Ioo (α x) (β x), (fstCoord p m x, last p m x, r) ∈ L)
    {j : Point (p.val + m.val) → Point k}
    (hn : ∀ x ∈ V, (𝓝[Ioo (α x) (β x)] (w x)).NeBot)
    (hl : ∀ x ∈ V, Tendsto (fun r ↦ b (fstCoord p m x, last p m x, r)) (𝓝[Ioo (α x) (β x)] (w x))
      (𝓝 (j x))) : S.DefMap V j := by
  apply map_of_test
  apply iff_test (trace_graph hkn hf hb ha hc hw (Nat.add_pos_right _ k.pos)
    (first _ _) (second _ _))
  intro i
  apply and_congr_right
  intro hi
  rw [trace_iff (hL _ hi)]
  have := hn _ hi
  exact ⟨fun h ↦ tendsto_nhds_unique h (hl _ hi),fun he ↦ he.symm ▸ hl _ hi⟩

/-- Lemma 3.24 (lem:band-cells, eq:parameter-increments), both
definable endpoint maps on a compatible band, before the second
decomposition in the proof. No open or full-dimensional base is needed. -/
theorem increments (hkn : k.val ≤ n.val)
    (hf : S.DefSet ((fun z ↦ concatenate (external z) (f z)) '' L))
    (hb : ∀ z ∈ L, ∀ i, b z i = f z (Fin.castLE hkn i))
    (hbd : Bornology.IsBounded (b '' L)) {B : Set (Point p × Point m × ℝ)}
    (hL : B ⊆ L) (hP : ∀ ν, B ⊆ P L b ν ∨ Disjoint B (P L b ν))
    {V : Set (Point (p.val + m.val))} {α β : Point (p.val + m.val) → ℝ}
    (ha : S.DefScalar V α) (hc : S.DefScalar V β) (hlt : ∀ x ∈ V, α x < β x)
    (hB : ∀ x ∈ V, ∀ r ∈ Ioo (α x) (β x), (fstCoord p m x, last p m x, r) ∈ B)
    (hd : ∀ x ∈ V, ∀ r ∈ Ioo (α x) (β x),
      DifferentiableAt ℝ (fun E ↦ f (fstCoord p m x, last p m x, E)) r) :
    ∃ l h : Point (p.val + m.val) → Point k, S.DefMap V l ∧ S.DefMap V h ∧
      ∀ x ∈ V, let g := fun r ↦ b (fstCoord p m x, last p m x, r)
      Tendsto (fun E ↦ ‖g E - l x‖) (𝓝[>] (α x)) (𝓝 0) ∧
      Tendsto (fun E ↦ ‖g E - h x‖) (𝓝[<] (β x)) (𝓝 0) ∧
      ∀ E ∈ Ioo (α x) (β x), ⟪epsilon B L b,deriv g E⟫ =
        ∑ i, |deriv (fun r ↦ g r i) E| := by
  classical
  have he (x) (hx : x ∈ V) := on_band hkn hb hbd hL hP (hlt x hx) (hB x hx) (hd x hx)
  dsimp only at he
  choose! l h hl hh hs using he
  have hm := fun x hx r hr ↦ hL (hB x hx r hr)
  refine ⟨l,h,trace_def hkn hf hb ha hc ha hm ?_ ?_,
    trace_def hkn hf hb ha hc hc hm ?_ ?_,fun x hx ↦ ⟨hl x hx,hh x hx,hs x hx⟩⟩
  · intro x hx
    rw [nhdsWithin_Ioo_eq_nhdsGT (hlt x hx)]
    infer_instance
  · intro x hx
    rw [nhdsWithin_Ioo_eq_nhdsGT (hlt x hx)]
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (hl x hx)
  · intro x hx
    rw [nhdsWithin_Ioo_eq_nhdsLT (hlt x hx)]
    infer_instance
  · intro x hx
    rw [nhdsWithin_Ioo_eq_nhdsLT (hlt x hx)]
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (hh x hx)

#print axioms trace_def
#print axioms increments

end DefinableGradient.Levels.BandCells
