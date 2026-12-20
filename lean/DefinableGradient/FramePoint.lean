module

public import DefinableGradient.FrameSqrt
public import DefinableGradient.RankJacobian

/-! # The zero-dimensional base case of Lemma 2.46 -/

@[expose] public section
noncomputable section
open Set WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder
namespace DefinableGradient.NormalChart
open Time

/-- Lemma 2.46 (nri:s2:frame), coordinates of the vertical inclusion. -/
theorem frame_vertical_entry {m k : ℕ} (E : Matrix (Fin (m + k)) (Fin k) ℝ)
    (hv : ∀ v, toEuclideanLin E v = concatenate (0 : Point m) v)
    (i j : Fin k) : E (i.natAdd m) j = (1 : Mat k) i j := by
  have he := congrArg WithLp.ofLp (hv (toLp 2 (Pi.single j 1)))
  change E.mulVec (Pi.single j 1) = Fin.append (0 : Fin m → ℝ) (Pi.single j 1) at he
  rw [mulVec_single_one] at he
  have hi := congrFun he (i.natAdd m)
  rw [Fin.append_right] at hi
  simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using hi

/-- Lemma 2.46 (eq:chart:block), the vertical inclusion identifies the whole
ambient space when the base is a point. -/
theorem frame_point_algebra {k : ℕ} (E : Matrix (Fin (0 + k)) (Fin k) ℝ)
    (hv : ∀ v, toEuclideanLin E v = concatenate (0 : Point 0) v)
    (G : Mat (0 + k)) (hG : G.PosDef) (A : Matrix (Fin (0 + k)) (Fin 0) ℝ) :
    let B := CFC.sqrt G⁻¹
    let N := B * E
    let V : Mat k := fun i j ↦ N (i.natAdd 0) j
    N = (columns (0 : Matrix (Fin 0) (Fin k) ℝ)ᵀ Vᵀ)ᵀ ∧
    Nᵀ * G * N = 1 ∧ Nᵀ * G * E * V = 1 ∧
    (columns A N).det * (Aᵀ * G * A).det ≠ 0 := by
  intro B N V
  have he := frame_vertical_entry E hv
  have hee : Eᵀ * E = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_add, transpose_apply, he, Matrix.one_apply]
    simp [eq_comm]
  have hB : Bᵀ * G * B = 1 := FrameCalc.inverse_sqrt_identity hG
  have hn : Nᵀ * G * N = 1 := by
    unfold N
    rw [transpose_mul, Matrix.mul_assoc Eᵀ, ← Matrix.mul_assoc _ B E,
      Matrix.mul_assoc Eᵀ, hB, Matrix.mul_one, hee]
  have hev : E * V = N := by
    ext i j
    cases i using Fin.addCases with
    | left i => exact Fin.elim0 i
    | right i =>
      rw [Matrix.mul_apply]
      simp only [he, Matrix.one_apply]
      simp [V]
  have hs : columns A N = B := by
    ext i j
    cases j using Fin.addCases with
    | left j => exact Fin.elim0 j
    | right j =>
      simp only [columns, Fin.append_right]
      unfold N
      rw [Matrix.mul_apply, Fin.sum_univ_add]
      simp only [he, Matrix.one_apply]
      simp
  refine ⟨?_, hn, ?_, ?_⟩
  · ext i j
    cases i using Fin.addCases with
    | left i => exact Fin.elim0 i
    | right i =>
      exact (Fin.append_right ((0 : Matrix (Fin 0) (Fin k) ℝ)ᵀ j) (Vᵀ j) i).symm
  · rwa [Matrix.mul_assoc, hev]
  · rw [hs, show Aᵀ * G * A = 1 from Subsingleton.elim _ _, Matrix.det_one, mul_one]
    exact Matrix.det_ne_zero_of_left_inverse hB

#print axioms frame_vertical_entry
#print axioms frame_point_algebra


/-- Lemma 2.46 (nri:s2:frame), all twelve conclusions on a zero-dimensional
base. The distance function is one and the normal frame is the positive
inverse square root of the metric composed with vertical insertion. -/
theorem frame_point :
  ∀ (𝓢 : OMinimal) (k : ℕ+) (L ε : ℝ) (β : ℚ) 𝔹 M J 𝓓 b h P 𝓤 M₀ E,
  FrameData 𝓢 0 k L ε β 𝔹 M J 𝓓 b h P 𝓤 M₀ E →
  ∀ j : ℕ+, 3 ≤ j.val →
  ∃ H : ℝ, 1 ≤ H ∧ ∃ U ⊆ 𝓤, IsOpen U ∧ 𝓢.DefSet U ∧
  ∃ δ : Point 0 → ℝ, 𝓢.DefScalar univ δ ∧ (∀ u, δ u ∈ Icc 0 1) ∧
  ∃ (NH : Point 0 → Matrix (Fin 0) (Fin k) ℝ) (NV : Point 0 → Mat k)
    (N : Point 0 → Matrix (Fin (0 + k.val)) (Fin k) ℝ),
    ContDiffOn ℝ j.val NH U ∧ ContDiffOn ℝ j.val NV U ∧
    ContDiffOn ℝ j.val N U ∧ 𝓢.DefMap U (flatten ∘ N) ∧ J ∩ b ⁻¹' U ∈ 𝓓 ∧
    (∀ u ∈ U, N u = (columns (NH u)ᵀ (NV u)ᵀ)ᵀ) ∧
    ContDiffOn ℝ (j.val + 1 : ℕ) P U ∧ ContDiffOn ℝ j.val (M ∘ P) U ∧
    (0 < (0 : ℕ) → 0 ∉ U) ∧ U = δ ⁻¹' Ioc 0 1 ∧ (∀ u, δ u = cappedDistance U u) ∧
    (∀ u ∈ U, (0 : ℕ) = 0 → P u = 0 ∧ δ u = 1 ∧ N u = CFC.sqrt (M₀ u)⁻¹ * E) ∧
    (∀ u ∈ U \ {0}, ‖fderiv ℝ (M ∘ P) u‖ ≤ H * ‖u‖ ^ ((β : ℝ) - 1)) ∧
    (∀ u ∈ U, (jacobian P u)ᵀ * M₀ u * N u = 0) ∧
    (∀ u ∈ U, (N u)ᵀ * M₀ u * N u = 1) ∧
    (∀ u ∈ U, (N u)ᵀ * M₀ u * E * (NV u - jacobian h u * NH u) = 1) ∧
    ∀ u ∈ U, ∀ (S : Mat (0 + k.val)) (g : Mat 0),
      S = columns (jacobian P u) (N u) → g = (jacobian P u)ᵀ * M₀ u * jacobian P u →
      S.det * g.det ≠ 0 ∧ ‖S‖ + ‖S⁻¹‖ + ‖g‖ + ‖g⁻¹‖ +
        δ u * (‖fderiv ℝ (fderiv ℝ P) u‖ + ‖fderiv ℝ N u‖) ≤ H := by
  intro 𝓢 k L ε β 𝔹 M J 𝓓 b h P 𝓤 M₀ E f j _
  have hp : P 0 = 0 := by
    rw [f.graph, f.zero]
    apply norm_eq_zero.mp
    rw [← sq_eq_zero_iff, Fourth.norm_cat, norm_zero, norm_zero]
    simp
  have hu : P 0 ∈ 𝔹 := by
    rw [f.ball, hp]
    exact Metric.mem_ball_self f.radius
  have hs : (univ : Set (Point 0)) ⊆ 𝓤 := by
    intro u _
    rw [f.base, Subsingleton.elim u 0]
    exact hu
  have hg : (M₀ 0).PosDef := by
    rw [f.pullback 0 (hs (mem_univ _))]
    exact (f.metric _ hu).2
  let N := CFC.sqrt (M₀ 0)⁻¹ * E
  let NV : Mat k := fun i j ↦ N (i.natAdd 0) j
  let A := jacobian P 0
  let S := columns A N
  let g := Aᵀ * M₀ 0 * A
  obtain ⟨hblock, hn, hv, hd⟩ := frame_point_algebra E f.vertical (M₀ 0) hg A
  let F := fun _ : Point 0 ↦ N
  let H := ‖S‖ + ‖S⁻¹‖ + ‖g‖ + ‖g⁻¹‖ +
    1 * (‖fderiv ℝ (fderiv ℝ P) 0‖ + ‖fderiv ℝ F 0‖)
  have hP : P = fun _ ↦ P 0 := funext fun x ↦ congrArg P (Subsingleton.elim x 0)
  refine ⟨max 1 H, le_max_left _ _, univ, hs, isOpen_univ,
    (𝓢.defSet_zero univ).mpr (Or.inr rfl), fun _ ↦ 1, RankAux.point_def _ _ _,
    fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ ↦ 0, fun _ ↦ NV, F,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, RankAux.point_def _ _ _, ?_,
    fun _ _ ↦ hblock, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using f.time.self_mem
  · rw [hP]
    exact contDiffOn_const
  · rw [hP]
    exact contDiffOn_const
  · exact fun h ↦ (lt_irrefl _ h).elim
  · ext
    simp
  · intro u
    simp [cappedDistance]
  · intro u _ _
    rw [Subsingleton.elim u 0]
    exact ⟨hp, rfl, rfl⟩
  · intro u hu
    exact (hu.2 (Subsingleton.elim u 0)).elim
  · intro u _
    exact Subsingleton.elim _ _
  · intro u _
    rw [Subsingleton.elim u 0]
    exact hn
  · intro u _
    rw [Subsingleton.elim u 0, Matrix.mul_zero, sub_zero]
    exact hv
  · rintro u _ _ _ rfl rfl
    rw [Subsingleton.elim u 0]
    exact ⟨hd, le_max_right _ _⟩

#print axioms frame_point

end DefinableGradient.NormalChart
