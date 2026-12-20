module

public import DefinableGradient.FootCoefficient
public import DefinableGradient.FrameRead

/-! # Uniform derivative bounds for matrix and differential observations -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.Foot
open Matrix OMinimal Formula Minimum

open FrameSmooth
variable (C : Disk) {V : Set (Point C.m)} {ε : ℝ}

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:small), Lemma 3.8 applied to
a bounded coordinate encoding with a contractive linear decoder. -/
theorem observe {q : ℕ} (hq : 0 < q) (hv : V ∈ C.family) (ho : IsOpen V)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j : Point C.m → Point q} {g : Point C.m → F} (T : Point q →L[ℝ] F)
    (ht : ‖T‖ ≤ 1) (he : T ∘ j = g)
    (hc : ContDiffOn ℝ 1 j C.U) (hd : C.S.DefMap C.U j) (hb : Bornology.IsBounded (j '' V))
    (hε : 0 < ε) :
    ∃ E ∈ C.family, ∀ y ∈ E, ∀ u ∈ Metric.closedBall y (C.a y),
      u ∈ V ∧ C.a y * ‖fderiv ℝ g u‖ ≤ ε := by
  obtain ⟨E,hE,h⟩ := C.toWidth.observation (q := ⟨q,hq⟩) one_pos hε hv ho
    (hc.mono hv.1) hb (C.S.defMap_subset C.positiveDim hq hd hv.2.1 hv.1)
  refine ⟨E,hE,fun y hy u hu ↦ ?_⟩
  obtain ⟨hv',ha⟩ := h y hy u (by rwa [one_mul])
  have hp := C.width.2.1 _ (hE.1 hy)
  have hdj := (hc.contDiffAt (C.base.1.mem_nhds (hv.1 hv'))).differentiableAt one_ne_zero
  have hh : C.a y * ‖fderiv ℝ j u‖ ≤ ε :=
    (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (norm_nonneg _))).trans ha
  exact ⟨hv',(read_bound T he hdj hp.le hh).trans (mul_le_of_le_one_left hε.le ht)⟩

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:small), read matrix entries
in the given Euclidean operator norm. -/
theorem matrix_observe {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (hv : V ∈ C.family)
    (ho : IsOpen V) {M : Point C.m → Matrix (Fin d) (Fin n) ℝ}
    (hc : ContDiffOn ℝ 1 M C.U) (hg : C.S.DefMap C.U (flatten ∘ M))
    {H : ℝ} (hb : ∀ x ∈ V, ‖M x‖ ≤ H) (hε : 0 < ε) :
    ∃ E ∈ C.family, ∀ y ∈ E, ∀ u ∈ Metric.closedBall y (C.a y),
      u ∈ V ∧ C.a y * ‖fderiv ℝ M u‖ ≤ ε :=
  observe C (j := flatten ∘ M) (Nat.mul_pos hd hn) hv ho (readMatrix d n) (read_norm _ _)
    (funext fun _ ↦ unflat_flatten _) (pack_regular (j := 1) hc) hg (pack_bounded hb) hε

/-- Lemma 3.13 (nri:glorder:dual, eq:disk:small), DP as a bounded
observation. The decoded derivative is D²P. -/
theorem second_observe (hv : V ∈ C.family) (ho : IsOpen V)
    {H : ℝ} (hb : ∀ x ∈ V, ‖fderiv ℝ C.P x‖ ≤ H) (hε : 0 < ε) :
    ∃ E ∈ C.family, ∀ y ∈ E, ∀ u ∈ Metric.closedBall y (C.a y),
      u ∈ V ∧ C.a y * ‖fderiv ℝ (fderiv ℝ C.P) u‖ ≤ ε := by
  have hd := (dim C.m C.k).pos
  have hP := Barrier.NoReturn.position C.toNormal
  refine observe C (Nat.mul_pos hd C.positiveDim) hv ho _ (action_read_norm _ _)
    (read_jac C.P) (pack_regular (j := 1) ((graph_regular C).2.of_le (by norm_num)))
    (RankAux.jacobian_def hd C.base.1 hP.2 (hP.1.of_le (by norm_num))) ?_ hε
  exact pack_bounded (C := H) fun u hu ↦ (jac_norm _ _).trans_le (hb u hu)

#print axioms observe
#print axioms matrix_observe
#print axioms second_observe

end DefinableGradient.NormalChart.Foot
