module

public import DefinableGradient.ReturnDiskGridSections

/-! # The work grid on the open restriction for Lemma 6.5 -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.DiskWork
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

variable (C : Comparison) {A X : Set (Point C.m)} {M : ℝ} {r : ℕ}
    {e v f : Fin r → Point C.m × ℝ → ℝ} {d : Fin r → ℝ → ℝ}
    {w : Point C.m × ℝ → ℝ}

/-- Lemma 6.5 (lem:return-work, eq:return-grid). From the conclusions of
Theorem 3.32 and the open restriction used for the chain rule, construct
one finite grid on a retained open set, with the prescribed spacing
and work bounds. The rows are defined on the whole retained set. -/
theorem work_grid (Ω : Set (Point C.m × Point C.k))
    (hΩ : C.D ⊆ Ω) (hB : Bornology.IsBounded (C.H '' Ω))
    (ha : A ∈ C.T) (ho : IsOpen A) (hx : X ∈ C.T) (hxa : X ⊆ A)
    (hinfo : ∀ i, ContDiffOn ℝ 2 (e i) (A ×ˢ Ioo 0 1) ∧
      Cap.DefGraph C.S (A ×ˢ Ioo 0 1) (singletonCoord ∘ e i) ∧
      ContinuousOn (v i) (A ×ˢ univ) ∧ MapsTo (v i) (A ×ˢ univ) (Icc 0 1) ∧
      Cap.DefGraph C.S (A ×ˢ univ) (singletonCoord ∘ v i) ∧ Density C.S A M (f i) ∧
      ContinuousOn (d i) (Icc 0 1) ∧ MapsTo (d i) (Icc 0 1) (Icc 0 M) ∧
      MonotoneOn (d i) (Icc 0 1))
    (hlabel : ∀ i, ∀ y ∈ A, ∀ t ∈ Ioo 0 1, (y, e i (y, t)) ∈ C.E ∧
      0 < deriv (fun x ↦ e i (y, x)) t ∧ v i (y, e i (y, t)) = t)
    (hmono : ∀ i, ∀ y ∈ A, Monotone (fun E ↦ v i (y, E)))
    (hrange : ∀ y ∈ A, ∀ i j, i < j → ∀ t ∈ Ioo 0 1, ∀ t' ∈ Ioo 0 1, e i (y, t) < e j (y, t'))
    (hstack : ∀ y ∈ A, ∀ E, w (y, E) = ∑ i, primitive (f i) y (v i (y, E)))
    (hunif : ∀ i, Uniform C.T A (primitive (f i)) (d i)) :
    ∃ G ∈ C.T, IsOpen G ∧ G ⊆ X ∧ ∃ (l : ℕ+) (α : Point l) (h : Point C.m → Point l),
      WorkGrid C.S G w l α h := by
  have he (i) := And.intro (hinfo i).1 (hinfo i).2.1
  have hv (i) := (hinfo i).2.2.2.1
  have hf (i) := (hinfo i).2.2.2.2.2.1
  have hd (i) := (hinfo i).2.2.2.2.2.2
  have hi (i y) (hy : y ∈ A) (t) (ht : t ∈ Ioo 0 1) := (hlabel i y hy t ht).2.2
  have ht (i y) (hy : y ∈ A) (E) :
      {s ∈ Ioo 0 1 | e i (y,s) < E} = Ioo 0 (v i (y,E)) :=
    truncate (e := fun s ↦ e i (y,s)) (v := fun a ↦ v i (y,a))
      ((he i).1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun _ hs ↦ ⟨hy,hs⟩)) (fun z ↦ hv i (show (y,z) ∈ _ from ⟨hy,trivial⟩))
      (hmono i y hy) (hi i y hy) E
  have hd' (i) := (hd i).2.1
  have hz (i) := (primitive_error C ha (hf i) (hd' i) (hunif i)).2
  have hc := samples_closure (fun i ↦ (hd i).1) (fun i ↦ (hd i).2.2) hz
  have hl (i s) (hs : s ∈ Ioo 0 1) :=
    sample_limit C ha ho hf hd' hunif hstack hv ht hi hrange i hs
  let b := -1 - sSup ({0} ∪ (fun z ↦ |C.H z|) '' Ω)
  obtain ⟨hmax,hzero⟩ := total_limit C ha ho hf hd' hunif hstack hv ht (b := b)
    (fun i y hy s hs ↦ below_above C Ω hΩ hB _ (hlabel i y hy s hs).1)
  exact grid_sections C ha hx hxa hc (Or.inl rfl)
    (fun _ h ↦ realize_sample C ha he (fun y hy ↦ (hzero y hy).2.1) hl h)
    hmax (fun y hy ↦ (hzero y hy).2.2)

#print axioms work_grid

end DefinableGradient.Return.DiskWork
