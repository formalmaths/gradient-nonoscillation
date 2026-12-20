module

public import DefinableGradient.FrameOriginalSelect
public import DefinableGradient.FrameBase

/-! # A common smooth cell for the position and the restricted metric -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.NormalChart
open Time Formula Minimum OMinimal

open FrameSmooth
variable {𝓢 : OMinimal} {m : ℕ} {k : ℕ+} {L ε : ℝ} {β : ℚ}
    {𝔹 : Set (Point (m + k.val))} {M : Point (m + k.val) → Mat (m + k.val)}
    {J : Set ℝ} {𝓓 : Set (Set ℝ)} {b : ℝ → Point m} {h : Point m → Point k}
    {P : Point m → Point (m + k.val)} {𝓤 : Set (Point m)}
    {M₀ : Point m → Mat (m + k.val)} {E : Matrix (Fin (m + k.val)) (Fin k) ℝ}
    (f : FrameData 𝓢 m k L ε β 𝔹 M J 𝓓 b h P 𝓤 M₀ E)

include f in
/-- Lemma 2.46 (nri:s2:frame), following eq:chart:restriction.
Apply cylindrical C^{j+1} decomposition compatibly with the two
finite regularity partitions on the ball and with the origin. Take
the unique cell selected by the complete open type. -/
theorem FrameData.smooth_base_original (hm : 0 < m) (j : ℕ+) (r : ℝ) (hr : 0 < r)
    (hs : Metric.ball (0 : Point m) r ⊆ 𝓤) :
    ∃ W ⊆ Metric.ball (0 : Point m) r, FrameCells.CellAt 𝓢 (j.val + 1) W ∧ IsOpen W ∧ 𝓢.DefSet W ∧
      J ∩ b ⁻¹' W ∈ 𝓓 ∧ 0 ∉ W ∧ 𝓢.DefMap W P ∧ 𝓢.DefMap W (flatten ∘ M₀) ∧
      ContDiffOn ℝ (j.val + 1 : ℕ) P W ∧ ContDiffOn ℝ j.val (M ∘ P) W := by
  let R := Metric.ball (0 : Point m) r
  have hd := Nat.add_pos_right m k.pos
  have hr' : 𝓢.DefSet R := 𝓢.defBall (n := ⟨m,hm⟩) 0 hr
  have hP := RankAux.position_def (RankAux.restrict_def hr' f.definableH) f.graph
  have hM : 𝓢.DefMap R (flatten ∘ (M ∘ P)) := by
    apply RankAux.compose_def hd hP (F := flatten ∘ M) f.definable
    exact fun u hu ↦ by have := hs hu; rwa [f.base] at this
  obtain ⟨X,hX,hx,hpc⟩ := FrameCells.regular_partition (j.val + 1) hd hr'
    (f := fun _ : Unit ↦ P) (fun _ ↦ hP)
  obtain ⟨Y,hY,hy,hmc⟩ := FrameCells.regular_partition (j.val + 1) (Nat.mul_pos hd hd) hr'
    (f := fun _ : Unit ↦ flatten ∘ (M ∘ P)) (fun _ ↦ hM)
  have : Finite X := hX.to_subtype
  have : Finite Y := hY.to_subtype
  let A : Option (X ⊕ Y) → Set (Point m) :=
    fun i ↦ i.elim {0} (Sum.elim Subtype.val Subtype.val)
  have ha (i) : 𝓢.DefSet (A i) := by
    rcases i with _|x|y
    · exact 𝓢.defSet_origin m
    · exact (hpc x x.property).1
    · exact (hmc y y.property).1
  obtain ⟨W,hcell,hop,hw,hl,hinc⟩ :=
    FrameCells.select (j.val + 1) f.time f.complete A ha
  have hR : J ∩ b ⁻¹' R ∈ 𝓓 := by
    apply f.time.upward (f.vanishing r hr) _ inter_subset_left
    exact fun t h ↦ ⟨h.1,Metric.mem_ball.mpr ((dist_eq_norm _ _).trans_lt h.2)⟩
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have h0 := (f.complete _ (𝓢.defSet_origin m)).2
    (Boundary.small_of_interior _ (interior_singleton _))
  have hV := f.time.inter (f.time.inter hl hR) h0
  have hn' := ne_empty_iff_nonempty.mp (ne_of_mem_of_not_mem hV f.time.proper)
  obtain ⟨t,⟨htw,htr⟩,hn⟩ := hn'
  have hnt : 0 ∉ W := by
    intro hz
    have hs := (hinc none).resolve_right (fun h ↦ disjoint_left.mp h hz rfl)
    exact hn.2 ⟨htw.1,hs htw.2⟩
  obtain ⟨x,⟨hX',htx⟩,_⟩ := hx.2 _ htr.2
  obtain ⟨y,⟨hY',hty⟩,_⟩ := hy.2 _ htr.2
  have hwx : W ⊆ x := (hinc (some (.inl ⟨x,hX'⟩))).resolve_right
    (fun h ↦ disjoint_left.mp h htw.2 htx)
  have hwy : W ⊆ y := (hinc (some (.inr ⟨y,hY'⟩))).resolve_right
    (fun h ↦ disjoint_left.mp h htw.2 hty)
  have hwr := hwx.trans (hx.1 x hX').1
  have hmw := 𝓢.defMap_subset hm (Nat.mul_pos hd hd) hM hw hwr
  have he : EqOn (flatten ∘ M₀) (flatten ∘ (M ∘ P)) W :=
    fun u hu ↦ congrArg flatten (f.pullback u (hs (hwr hu)))
  have hmw' : 𝓢.DefMap W (flatten ∘ M₀) := by
    unfold OMinimal.DefMap at *
    rwa [Set.EqOn.image_eq (show EqOn (fun u ↦ concatenate u ((flatten ∘ M₀) u))
        (fun u ↦ concatenate u ((flatten ∘ (M ∘ P)) u)) W from
      fun u hu ↦ congrArg (concatenate u) (he hu))]
  have hmc' : ContDiffOn ℝ (j.val + 1 : ℕ) (M ∘ P) W := by
    simpa only [unpack_matrix] using
      (readMatrix _ _).contDiff.comp_contDiffOn (((hmc y hY').2 ()).mono hwy)
  exact ⟨W,hwr,hcell,hop,hw,hl,hnt,𝓢.defMap_subset hm hd hP hw hwr,
    hmw',((hpc x hX').2 ()).mono hwx,hmc'.of_le (by exact_mod_cast Nat.le_succ _)⟩

#print axioms FrameData.smooth_base_original

end DefinableGradient.NormalChart
