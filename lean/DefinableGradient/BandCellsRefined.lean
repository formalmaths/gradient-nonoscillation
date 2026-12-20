module

public import DefinableGradient.BandCellsLists

/-! # Simultaneous trace refinement of all energy intervals -/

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

/-- Lemma 3.24 (lem:band-cells, eq:parameter-increments). Construct
both definable limits on every original interval before refining the
base a second time. Keep every refined cell, regardless of dimension. -/
theorem refined_lists (hkn : k.val ≤ n.val)
    (ht : S.DefSet T) (hu : S.DefSet U) (hL : S.DefSet (external '' L))
    (hf : S.DefSet ((fun z ↦ concatenate (external z) (f z)) '' L))
    (hb : ∀ z ∈ L, ∀ i, b z i = f z (Fin.castLE hkn i))
    (hbounded : ∀ t ∈ T, ∀ y ∈ U, Bornology.IsBounded {v | (t,y,v) ∈ L})
    (hbd : Bornology.IsBounded (b '' L)) :
    ∃ F : Set (Set (Point (p.val + m.val))), F.Finite ∧ IsPartition (joint '' (T ×ˢ U)) F ∧
      ∀ V ∈ F, S.DefSet V ∧ Cylinder S V ∧
      ∃ (r s : ℕ) (a c : Fin r → Point (p.val + m.val) → ℝ)
        (g : Fin s → Point (p.val + m.val) → ℝ) (ε : Fin r → Point k)
        (l h : Fin r → Point (p.val + m.val) → Point k),
      (∀ i j, IsSign (ε i j)) ∧
      (∀ i, S.DefScalar univ (a i) ∧ ContDiffOn ℝ 2 (a i) V) ∧
      (∀ i, S.DefScalar univ (c i) ∧ ContDiffOn ℝ 2 (c i) V) ∧
      (∀ j, S.DefScalar univ (g j) ∧ ContDiffOn ℝ 2 (g j) V) ∧
      (∀ i, S.DefMap V (l i) ∧ ContDiffOn ℝ 2 (l i) V) ∧
      (∀ i, S.DefMap V (h i) ∧ ContDiffOn ℝ 2 (h i) V) ∧
      (∀ x ∈ V, Pieces {v | (fstCoord p m x, last p m x, v) ∈ L}
        (fun i ↦ a i x) (fun i ↦ c i x) (fun j ↦ g j x)) ∧
      (∀ j, ∃ B, ContDiffOn ℝ 2 f B ∧ ∀ x ∈ V, (fstCoord p m x, last p m x, g j x) ∈ B) ∧
      ∀ i, (∃ B, S.DefSet (external '' B) ∧ ContDiffOn ℝ 2 f B ∧
        ∀ x ∈ V, ∀ v, (fstCoord p m x, last p m x, v) ∈ B ↔ v ∈ Ioo (a i x) (c i x)) ∧
        ∀ x ∈ V, let w := fun v ↦ b (fstCoord p m x, last p m x, v)
        Tendsto (fun E ↦ ‖w E - l i x‖) (𝓝[>] (a i x)) (𝓝 0) ∧
        Tendsto (fun E ↦ ‖w E - h i x‖) (𝓝[<] (c i x)) (𝓝 0) ∧
        ∀ E ∈ Ioo (a i x) (c i x), ⟪ε i, deriv w E⟫ =
          ∑ j, |deriv (fun r ↦ w r j) E| := by
  classical
  obtain ⟨F,hF,hp,h⟩ := energy_lists hkn ht hu hL hf hb hbounded
  apply refine_parts hF hp
  intro V hv
  obtain ⟨hV,_,r,s,a,c,g,ha,hc,hg,hpieces,hgraph,hbands⟩ := h V hv
  choose B hBL hBP hBdef hBf hB using hbands
  have hinc (i : Fin r) := increments hkn hf hb hbd (hBL i) (hBP i)
    (scalar_on_base (ha i).1 hV) (scalar_on_base (hc i).1 hV)
    (fun x hx ↦ (hpieces x hx).1 i) (fun x hx v hv ↦ (hB i x hx v).mpr hv)
  have hdiff (i : Fin r) (x) (hx : x ∈ V) (v) (hv : v ∈ Ioo (a i x) (c i x)) :
      DifferentiableAt ℝ (fun E ↦ f (fstCoord p m x,last p m x,E)) v := by
    have hd : ContDiffOn ℝ 2 (fun E ↦ f (fstCoord p m x,last p m x,E)) (Ioo (a i x) (c i x)) :=
      (hBf i).comp (contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id))
        (fun E hE ↦ (hB i x hx E).mpr hE)
    exact (hd.differentiableOn (by norm_num) v hv).differentiableAt (isOpen_Ioo.mem_nhds hv)
  choose l u hl hu' hlim using fun i ↦ hinc i (hdiff i)
  have hmap (i : Fin r ⊕ Fin r) : S.DefMap V (Sum.elim l u i) := by
    rcases i with i|i
    · exact hl i
    · exact hu' i
  obtain ⟨G,hG,hg',hW⟩ := trace_partition k.pos hV hmap
  refine ⟨G,hG,hg',?_⟩
  intro W hw
  have hsub := (hg'.1 W hw).1
  obtain ⟨hwdef,hwc,hreg⟩ := hW W hw
  have hd := Nat.add_pos_left p.pos m.val
  refine ⟨hwdef,hwc,r,s,a,c,g,fun i ↦ epsilon (B i) L b,l,u,
    fun i ↦ epsilon_sign (B i),fun i ↦ ⟨(ha i).1,(ha i).2.mono hsub⟩,
    fun i ↦ ⟨(hc i).1,(hc i).2.mono hsub⟩,fun j ↦ ⟨(hg j).1,(hg j).2.mono hsub⟩,
    fun i ↦ ⟨S.defMap_subset hd k.pos (hl i) hwdef hsub,hreg (.inl i)⟩,
    fun i ↦ ⟨S.defMap_subset hd k.pos (hu' i) hwdef hsub,hreg (.inr i)⟩,
    fun x hx ↦ hpieces x (hsub hx),?_,?_⟩
  · intro j
    obtain ⟨C,hf,he⟩ := hgraph j
    exact ⟨C,hf,fun x hx ↦ he x (hsub hx)⟩
  · exact fun i ↦ ⟨⟨B i,hBdef i,hBf i,fun x hx ↦ hB i x (hsub hx)⟩,
      fun x hx ↦ hlim i x (hsub hx)⟩

#print axioms refined_lists

end DefinableGradient.Levels.BandCells
