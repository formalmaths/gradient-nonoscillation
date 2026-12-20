module

public import DefinableGradient.ExceptionalProfileBounds
public import DefinableGradient.FrameRead
public import DefinableGradient.FrameMatrixDef

/-! # The two definable matrix limits on the base family -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ExceptionalProfile
open Matrix OMinimal Formula Minimum Time FrameRows

open FrameCalc FrameSmooth

variable (C : Width)

/-- Lemma 3.35 (nri:r3:good, eq:s3-frame-limit), both matrices
are definable on the original open domain. -/
theorem definable :
    C.S.DefMap C.U (flatten ∘ vertical C) ∧ C.S.DefMap C.U (flatten ∘ jacobian C.h) := by
  have hm := C.positiveDim
  have hk := C.k.pos
  have hj : MDef C.S C.U (jacobian C.h) :=
    RankAux.jacobian_def hk C.base.1 C.graph.2.1 (C.graph.1.of_le (by norm_num))
  have hn : MDef C.S C.U (a := C.m + C.k.val) (b := C.k.val) C.N := C.frame.2
  refine ⟨?_,hj⟩
  have hv := hn.combine hj hm (Nat.mul_pos (Nat.add_pos_right _ hk) hk) (Nat.mul_pos hk hm)
    (fun N J ↦ lower C.m C.k.val N - J * upper C.m C.k.val N) (by
      intro n X Y hx hy
      have hu : Terms (fun z ↦ upper C.m C.k.val (X z)) :=
        fun i j ↦ hx (i.castAdd C.k.val) j
      exact fun i j ↦ (hx (i.natAdd C.m) j).sub ((hy.mul hu) i j))
  exact hv

/-- Lemma 3.35 (nri:r3:good, eq:s3-frame-limit). Apply 3.5 to
flattened matrices and pass back to the operator norm with the continuous
linear coordinate identification. -/
theorem matrix_limit {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {O} (ho : O ∈ C.family) {F : Point C.m → Matrix (Fin a) (Fin b) ℝ}
    (hd : C.S.DefMap C.U (flatten ∘ F)) {H : ℝ} (h : ∀ y ∈ O, ‖F y‖ ≤ H) :
    ∃ A : Matrix (Fin a) (Fin b) ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ D ∈ C.family, D ⊆ O ∧ ∀ y ∈ D, ‖F y - A‖ < ε := by
  have hn := Nat.mul_pos ha hb
  have he := C.S.defMap_subset C.positiveDim hn hd ho.2.1 ho.1
  obtain ⟨v,hv⟩ := C.complete_family.convergence (q := ⟨_,hn⟩) ho _ (pack_bounded h) he
  change Point (a * b) at v
  refine ⟨readMatrix a b v,?_⟩
  intro ε hε
  obtain ⟨D,hD,hc⟩ := hv _ (half_pos hε)
  refine ⟨_,C.complete_family.inter_mem ho hD,inter_subset_left,?_⟩
  intro y hy
  have hh : ‖flatten (F y) - v‖ ≤ ε / 2 := (hc y hy.1 hy.2).trans_eq (mul_one _)
  have hle := (readMatrix a b).le_opNorm (flatten (F y) - v)
  rw [map_sub,show readMatrix a b (flatten (F y)) = F y from unflat_flatten _] at hle
  exact lt_of_le_of_lt (hle.trans (mul_le_of_le_one_left (norm_nonneg _) (read_norm a b)))
    (hh.trans_lt (half_lt_self hε))

#print axioms definable
#print axioms matrix_limit

end DefinableGradient.NormalChart.ExceptionalProfile
