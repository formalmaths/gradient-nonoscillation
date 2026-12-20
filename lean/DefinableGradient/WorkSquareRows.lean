module

public import DefinableGradient.LevelChainOriginal
public import DefinableGradient.ClearanceVector

/-! # Slow variation of all observation coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkSquare
open Matrix OMinimal Formula Minimum NormalChart

open FrameWeighted

variable (C : Reserve)

/-- Lemma 3.28 (lem:work-square, eq:work-cut), use slow variation
on every scalar component of the given observation. -/
theorem slow_row (i : Fin C.n) {c : ℝ} (hc : 0 < c) :
    ∃ D ∈ C.T, ∀ x ∈ D, x ∈ C.V →
      ‖C.a x • fderiv ℝ (fun y ↦ C.j y i) x‖ ≤ c := by
  let g := fun x ↦ C.j x i
  have hg : ContDiffOn ℝ 1 g C.V :=
    (EuclideanSpace.proj i : Point C.n →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (C.rows.1.of_le (by norm_num))
  have hb : Bornology.IsBounded (g '' C.V) := by
    obtain ⟨K,hK⟩ := C.rows.2.1.exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨K,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (PiLp.norm_apply_le (C.j x) i).trans (hK _ (mem_image_of_mem C.j hx))
  obtain ⟨D,hD,h⟩ := C.slow C.V C.mem.1 C.mem.2 g hb
    (RankAux.coord_def C.m.pos C.n.pos C.rows.2.2.1 i) hg c hc
  refine ⟨D,hD,fun x hx hv ↦ ?_⟩
  have he : fstCoord C.m 0 x = x := by
    ext i
    exact congrArg (fun j ↦ x j) (Fin.ext rfl)
  exact (h x hv (by rwa [he])).trans_eq (mul_one c)

/-- Lemma 3.28 (lem:work-square, eq:work-cut), intersect the finitely
many restrictions and combine all entries into an operator bound. -/
theorem slow_vector {ε : ℝ} (hε : 0 < ε) :
    ∃ D ∈ C.T, D ⊆ C.V ∧ ∀ x ∈ D, C.a x * ‖fderiv ℝ C.j x‖ ≤ ε := by
  have hm := C.m.pos
  have hq := C.n.pos
  let c := ε / (Real.sqrt C.m.val * Real.sqrt C.n.val)
  have hc : 0 < c := by unfold c; positivity
  have h (s : Finset (Fin C.n)) : ∃ D ∈ C.T, D ⊆ C.V ∧ ∀ x ∈ D, ∀ i ∈ s,
      ‖C.a x • fderiv ℝ (fun y ↦ C.j y i) x‖ ≤ c := by
    induction s using Finset.induction_on with
    | empty => exact ⟨C.V,C.mem.1,Subset.rfl,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨D,hd,hs,hh⟩ := ih
      obtain ⟨E,he,h'⟩ := slow_row C i hc
      refine ⟨_,C.family.inter_mem hd he,inter_subset_left.trans hs,fun x hx j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact h' x hx.2 (hs hx.1)
      · exact hh x hx.1 j hj
  obtain ⟨D,hd,hs,hh⟩ := h Finset.univ
  refine ⟨D,hd,hs,?_⟩
  intro x hx
  have ha := C.width.2.1 _ ((C.family.members _ C.mem.1).1 (hs hx))
  have hj := (C.rows.1.contDiffAt (C.mem.2.mem_nhds (hs hx))).differentiableAt (by norm_num)
  have hL : ‖C.a x • fderiv ℝ C.j x‖ ≤ Real.sqrt C.m.val * (Real.sqrt C.n.val * c) := by
    apply op_bound _ hc.le
    intro i j
    let e := EuclideanSpace.basisFun (Fin C.m) ℝ
    have he := (C.a x • fderiv ℝ (fun y ↦ C.j y j) x).le_of_opNorm_le
      (hh x hx j (Finset.mem_univ _)) (e i)
    rw [e.norm_eq_one,mul_one,Real.norm_eq_abs] at he
    change |C.a x * (fderiv ℝ C.j x (e i)) j| ≤ c
    rw [← D_coord hj]
    exact he
  rw [norm_smul,Real.norm_of_nonneg ha.le,← mul_assoc,
    show Real.sqrt C.m.val * Real.sqrt C.n.val * c = ε from
      mul_div_cancel₀ _ (by positivity)] at hL
  exact hL

#print axioms slow_row
#print axioms slow_vector

end DefinableGradient.Levels.WorkSquare
