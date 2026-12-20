module

public import DefinableGradient.ReturnDiskGridLimits

/-! # Definable sample sections on one open member -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.DiskWork
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

variable (C : Comparison) {A X : Set (Point C.m)} {M : ℝ} {r : ℕ}
    {e v f : Fin r → Point C.m × ℝ → ℝ} {d : Fin r → ℝ → ℝ}
    {w : Point C.m × ℝ → ℝ}

/-- Lemma 6.5 (lem:return-work, eq:return-grid). Realize a sample
either by the constant level below all bands or by evaluating one
of the given definable energy rows at a fixed interior label. -/
theorem realize_sample (ha : A ∈ C.T)
    (he : ∀ i, ContDiffOn ℝ 2 (e i) (A ×ˢ Ioo 0 1) ∧
      Cap.DefGraph C.S (A ×ˢ Ioo 0 1) (singletonCoord ∘ e i))
    {b : ℝ} (hb : ∀ y ∈ A, w (y, b) = 0)
    (hl : ∀ i, ∀ s ∈ Ioo 0 1,
      FamilyLimit (n := 0) C.T A (fun y ↦ w (y, e i (y, s))) (cumulative d i s))
    {x : ℝ} (hx : x ∈ samples d) :
    ∃ H : Point C.m → ℝ, ContDiffOn ℝ 2 H A ∧ C.S.DefScalar A H ∧
      FamilyLimit (n := 0) C.T A (fun y ↦ w (y, H y)) x := by
  have hm := C.m.pos
  have hd := (C.family.members _ ha).2
  rcases hx with h|h
  · rw [mem_singleton_iff.mp h]
    refine ⟨fun _ ↦ b,contDiffOn_const,?_,?_⟩
    · apply scalar_of_test
      exact ((first _ _).mem (Nat.succ_pos _) hm hd).conj
        ((second _ _ 0).eq (Formula.const b) C.S)
    intro ε hε
    exact ⟨A,ha,fun y hy _ ↦ by simp [hb y hy,hε.le]⟩
  obtain ⟨i,s,hs,rfl⟩ := mem_iUnion.mp h
  refine ⟨fun y ↦ e i (y,s),(he i).1.comp (contDiffOn_id.prodMk contDiffOn_const)
    (fun _ hy ↦ ⟨hy,hs⟩),?_,hl i s hs⟩
  have hg : C.S.DefScalar (Cap.pair '' (A ×ˢ Ioo 0 1)) (e i ∘ readPair) :=
    graph_iff.mp (he i).2
  apply scalar_of_test
  apply iff_test (scalar hg (Nat.succ_pos _) (Nat.succ_pos _)
    ((first C.m 1).cat (Formula.const s).single) (second C.m 1 0))
  intro z
  let y := fstCoord C.m 1 z
  change (Cap.pair (y,s) ∈ Cap.pair '' (A ×ˢ Ioo 0 1) ∧
    last C.m 1 z 0 = e i (readPair (Cap.pair (y,s)))) ↔ _
  rw [read_pair]
  refine and_congr_left fun _ ↦ ⟨?_,fun hy ↦ mem_image_of_mem _ ⟨hy,hs⟩⟩
  rintro ⟨w,hw,hw'⟩
  rw [Function.LeftInverse.injective read_pair hw'] at hw
  exact hw.1

/-- Lemma 6.5 (lem:return-work, eq:return-grid). Apply the compact
interval construction, realize its finitely many entries and retain
one common open member controlling those values and the supremum. -/
theorem grid_sections (ha : A ∈ C.T) (hx : X ∈ C.T) (hxa : X ⊆ A)
    {D : Set ℝ} {B : ℝ} (hD : closure D = Icc 0 B) (h₀ : 0 ∈ D)
    (hsec : ∀ x ∈ D, ∃ H : Point C.m → ℝ, ContDiffOn ℝ 2 H A ∧ C.S.DefScalar A H ∧
      FamilyLimit (n := 0) C.T A (fun y ↦ w (y, H y)) x)
    (ht : FamilyLimit (n := 0) C.T A (fun y ↦ ⨆ E, w (y, E)) B)
    (hw : ∀ y ∈ A, ∀ E, 0 ≤ w (y, E) ∧ w (y, E) ≤ ⨆ a, w (y, a)) :
    ∃ G ∈ C.T, IsOpen G ∧ G ⊆ X ∧ ∃ (l : ℕ+) (α : Point l) (h : Point C.m → Point l),
      WorkGrid C.S G w l α h := by
  let δ : ℝ := 1/8192
  have hp : 0 < δ := by norm_num [δ]
  obtain ⟨l,α,ha₀,_,ha₁,hm,hstep⟩ := finite_grid hD h₀ hp
  choose H hH hd hlim using fun i ↦ hsec _ (hm i)
  obtain ⟨V,hV,hmax⟩ := ht _ (half_pos hp)
  choose U hU hbound using fun i ↦ hlim i δ hp
  obtain ⟨G,hG,ho,hs,hb⟩ := WorkOrder.common C
    (C.family.interior_mem (C.family.inter_mem hx hV)) isOpen_interior hU
  have hGX : G ⊆ X := (hs.trans interior_subset).trans inter_subset_left
  have hGA := hGX.trans hxa
  let h : Point C.m → Point l := fun y ↦ WithLp.toLp 2 (fun i ↦ H i y)
  refine ⟨G,hG,ho,hGX,l,α,h,?_,?_,hstep,?_⟩
  · exact (show ContDiffOn ℝ 2 h A from contDiffOn_euclidean.mpr hH).continuousOn.mono hGA
  · exact C.S.defMap_subset C.m.pos l.pos
      (BandCells.array_def C.m.pos (C.family.members _ ha).2 hd)
      (C.family.members _ hG).2 hGA
  intro y hy i E
  have hy' := hGA hy
  have hi := hbound i y hy' (hb i hy)
  have hz := hmax y hy' (interior_subset (hs hy)).2
  rw [Real.norm_eq_abs,mul_one] at hi hz
  refine ⟨hi,?_,?_⟩
  · rw [ha₀]
    exact (sub_le_self _ hp.le).trans (hw y hy' E).1
  apply (hw y hy' E).2.trans
  change _ ≤ _ + δ
  have h' : (⨆ a, w (y,a)) - B ≤ δ / 2 := (abs_le.mp hz).2
  rw [add_comm]
  apply sub_le_iff_le_add.mp
  exact (sub_add_sub_cancel _ B _ ▸ (add_le_add h' ha₁.le).trans_eq (add_halves δ) :
    (⨆ a, w (y,a)) - α ⟨l.val-1,Nat.sub_lt l.pos Nat.one_pos⟩ ≤ δ)

#print axioms realize_sample
#print axioms grid_sections

end DefinableGradient.Return.DiskWork
