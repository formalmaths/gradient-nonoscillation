module

public import DefinableGradient.ReturnDiskGridCut

/-! # The finite grid of limiting work values -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.DiskWork
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

/-- Lemma 6.5 (lem:return-work, eq:return-grid). Heine–Borel gives
a finite cover by half-spacing balls about realizable values. Insert
the initial zero and sort. Testing at the midpoint of two neighboring
values controls the spacing, even if the total work vanishes. -/
theorem finite_grid {D : Set ℝ} {B δ : ℝ} (hD : closure D = Icc 0 B)
    (h₀ : 0 ∈ D) (hd : 0 < δ) :
    ∃ (l : ℕ+) (α : Point l),
      let first : Fin l := ⟨0,l.pos⟩
      let last : Fin l := ⟨l.val-1,Nat.sub_lt l.pos Nat.one_pos⟩
      α first = 0 ∧ 0 ≤ α last ∧ B - α last < δ / 2 ∧
      (∀ i, α i ∈ D) ∧ ∀ i j : Fin l, i.val + 1 = j.val → α j - α i ∈ Icc 0 δ := by
  have hs : D ⊆ Icc 0 B := hD ▸ subset_closure
  have hc : Icc 0 B ⊆ ⋃ a ∈ D, Metric.ball a (δ/2) := by
    intro x hx
    obtain ⟨a,ha,h⟩ := Metric.mem_closure_iff.mp (hD.symm ▸ hx) _ (half_pos hd)
    exact mem_iUnion₂.mpr ⟨a,ha,h⟩
  obtain ⟨Y,hY,hf,hcover⟩ := isCompact_Icc.elim_finite_subcover_image
    (b := D) (c := fun a ↦ Metric.ball a (δ/2)) (fun _ _ ↦ Metric.isOpen_ball) hc
  let T := (hf.insert 0).toFinset
  have hm (x : ℝ) : x ∈ T ↔ x = 0 ∨ x ∈ Y := by simp [T]
  have ht : 0 ∈ T := (hm _).mpr (Or.inl rfl)
  let l : ℕ+ := ⟨T.card,Finset.card_pos.mpr ⟨_,ht⟩⟩
  let p : Fin l ≃o T := T.orderIsoOfFin rfl
  let α : Point l := WithLp.toLp 2 (fun i ↦ (p i).val)
  let first : Fin l := ⟨0,l.pos⟩
  let last : Fin l := ⟨l.val-1,Nat.sub_lt l.pos Nat.one_pos⟩
  have hα (i) : α i ∈ D := by
    rcases (hm _).mp (p i).property with h|h
    · exact (show α i = 0 from h).symm ▸ h₀
    exact hY h
  have horder : Monotone α := fun _ _ h ↦ p.monotone h
  have close (x) (hx : x ∈ Icc 0 B) : ∃ i, |x - α i| < δ / 2 := by
    obtain ⟨a,ha,h⟩ := mem_iUnion₂.mp (hcover hx)
    obtain ⟨i,hi⟩ := p.surjective ⟨a,(hm a).mpr (Or.inr ha)⟩
    have he : α i = a := congrArg Subtype.val hi
    refine ⟨i,?_⟩
    rw [he,← Real.dist_eq]
    exact h
  refine ⟨l,α,?_,(hs (hα last)).1,?_,hα,?_⟩
  · obtain ⟨i,hi⟩ := p.surjective ⟨0,ht⟩
    have he : α i = 0 := congrArg Subtype.val hi
    exact ((horder (show first ≤ i from Nat.zero_le _)).trans_eq he).antisymm (hs (hα first)).1
  · obtain ⟨i,hi⟩ := close B ⟨(hs h₀).2,le_rfl⟩
    have h : i ≤ last := by change i.val ≤ l.val-1; omega
    exact (sub_le_sub_left (horder h) _).trans_lt (abs_lt.mp hi).2
  · intro i j hij
    have hle := horder (show i ≤ j by omega)
    refine ⟨sub_nonneg.mpr hle,?_⟩
    obtain ⟨k,hk⟩ := close ((α i + α j)/2)
      (by constructor <;> linarith [(hs (hα i)).1,(hs (hα j)).2])
    rcases show k ≤ i ∨ j ≤ k by omega with h|h
    · linarith [(abs_lt.mp hk).2,horder h]
    · linarith [(abs_lt.mp hk).1,horder h]

#print axioms finite_grid

end DefinableGradient.Return.DiskWork
