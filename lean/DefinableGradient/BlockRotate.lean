module

public import DefinableGradient.BlockRotateRank
public import DefinableGradient.Rotation
public import DefinableGradient.Exterior
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Rotating the full local flow of Theorem 2.22

The ambient metric transforms by conjugation. Its restricted graph is
obtained by projecting out the intermediate matrix in the original graph.
Lemma 2.49 then supplies the annular bound and the differential equation.
-/

@[expose] public section
noncomputable section
open Set Matrix WithLp
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient
namespace Rotation
open Minimum Formula OMinimal

/-- Theorem 2.22 (nri:block), eq:return-rotation, decode the coordinate
vector in Definition 1.5 as a square matrix. -/
def decode {d : ℕ} (v : Point (d * d)) : Mat d :=
  Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))

/-- Theorem 2.22 (nri:block), decoding recovers the entire matrix. -/
theorem decode_vector {d : ℕ} (A : Mat d) : decode (matrixVector A) = A := by
  ext i j
  simp only [decode, Matrix.of_apply, matrixVector, ofLp_toLp, Equiv.symm_apply_apply]

/-- Theorem 2.22 (nri:block), conjugation of a matrix tuple by a constant
matrix has polynomial entries in the coordinates of the tuple. -/
theorem conjugate_tuple {k d : ℕ} (A : Mat d)
    {u : Point k → Point (d * d)} (hu : Tuple u) :
    Tuple (fun t ↦ matrixVector (A.transpose * decode (u t) * A)) := by
  have h (i j : Fin d) : Term (fun t ↦ (A.transpose * decode (u t)) i j) := by
    simp only [Matrix.mul_apply]
    exact Term.sum (p := fun l t ↦ A.transpose i l * decode (u t) l j)
      (fun l ↦ (Formula.const _).mul (hu (finProdFinEquiv (l, j))))
  intro i
  let r := (finProdFinEquiv.symm i).1
  let c := (finProdFinEquiv.symm i).2
  change Term (fun t ↦ (A.transpose * decode (u t) * A) r c)
  exact Term.sum (p := fun l t ↦ (A.transpose * decode (u t)) r l * A l c)
    (fun l ↦ (h r l).mul (Formula.const _))

/-- Theorem 2.22 (nri:block), eq:return-rotation. Conjugate the values at
the inverse-rotated argument. The ball itself is unchanged. -/
theorem conjugate_def {S : OMinimal} {d : ℕ+} {ε : ℝ}
    {M : Point d → Mat d} (hm : S.DefMatrix (Metric.ball 0 ε) M)
    (R : Point d ≃ₗᵢ[ℝ] Point d) (A : Mat d) :
    S.DefMatrix (Metric.ball 0 ε) (fun y ↦ A.transpose * M (R.symm y) * A) := by
  let m := d.val * d.val
  let k := d.val + m
  have hm' := Nat.mul_pos d.pos d.pos
  have hk : 0 < k := Nat.add_pos_left d.pos _
  let x := fstCoord d.val m
  let v := last d.val m
  let P := fun (t : Point k) (u : Point m) ↦
    (R.symm (x t) ∈ Metric.ball (0 : Point d) ε ∧ u = matrixVector (M (R.symm (x t)))) ∧
      v t = matrixVector (A.transpose * decode u * A)
  have h : Test S (fun t ↦ ∃ u, P t u) :=
    exists_point hk hm' (P := P) <|
      (graph (f := fun y ↦ matrixVector (M y)) hm (Nat.add_pos_left hk _) d.pos
        (((first d.val m).lift m).rotate R.symm) (second k m)).conj
      (((second d.val m).lift m).eq (conjugate_tuple A (second k m)) S)
  unfold DefMatrix
  apply map_of_test
  apply iff_test h
  intro t
  have he : R.symm (x t) ∈ Metric.ball (0 : Point d) ε ↔ x t ∈ Metric.ball 0 ε := by
    simp only [Metric.mem_ball, dist_zero_right, R.symm.norm_map]
  constructor
  · rintro ⟨u, ⟨hu, rfl⟩, hv⟩
    rw [decode_vector] at hv
    exact ⟨he.mp hu, hv⟩
  · rintro ⟨hx, hv⟩
    exact ⟨_, ⟨he.mpr hx, rfl⟩, by rw [decode_vector]; exact hv⟩

variable {d : ℕ+} (R : Point d ≃ₗᵢ[ℝ] Point d)

/-- Theorem 2.22 (nri:block), the matrix of the inverse isometry. -/
def inverseMatrix : Mat d := Matrix.toEuclideanLin.symm R.symm.toLinearMap

/-- Theorem 2.22 (nri:block), the action of the conjugated matrix. -/
theorem conjugate_action (A : Mat d) (w : Point d) :
    toEuclideanLin ((inverseMatrix R).transpose * A * inverseMatrix R) (R w) =
      R (toEuclideanLin A w) := by
  rw [act_mul, act_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, inverseMatrix,
    LinearEquiv.apply_symm_apply, LinearIsometryEquiv.adjoint_toLinearMap_eq_symm]
  simp

/-- Theorem 2.22 (nri:block), conjugation preserves symmetry and positive
definiteness of the ambient field. -/
theorem conjugate_metric {A : Mat d} (hs : A = A.transpose) (hp : A.PosDef) :
    let B := (inverseMatrix R).transpose * A * inverseMatrix R
    B = B.transpose ∧ B.PosDef := by
  have hlin : Function.Injective (inverseMatrix R).mulVec := by
    intro a b hab
    have h : toEuclideanLin (inverseMatrix R) (toLp 2 a) =
        toEuclideanLin (inverseMatrix R) (toLp 2 b) := congrArg (toLp 2) hab
    rw [inverseMatrix, LinearEquiv.apply_symm_apply] at h
    exact (WithLp.toLp_injective 2) (R.symm.injective h)
  constructor
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ← hs, mul_assoc]
  · have h := hp.conjTranspose_mul_mul_same hlin
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

#print axioms decode
#print axioms decode_vector
#print axioms conjugate_tuple
#print axioms conjugate_def
#print axioms inverseMatrix
#print axioms conjugate_action
#print axioms conjugate_metric

end Rotation

/-- Theorem 2.22 (nri:block), eq:return-rotation. The rotated metric, domain,
potential and trajectory satisfy all of Setting 2.6 with unchanged constants
and with the flow equation and limit at the original endpoint. -/
theorem rotate_local {S : OMinimal} {d : ℕ+} {J : Set ℝ} {x : ℝ → Point d}
    {L ε : ℝ} {β : ℚ} {M : Point d → Mat d} {Ω : Set (Point d)} {F : Point d → ℝ}
    {X : Point d → Point d} (hf : LocalFlow S d L ε β M Ω F X J x)
    (R : Point d ≃ₗᵢ[ℝ] Point d) :
    ∃ N : Point d → Mat d,
      (∀ z ∈ Metric.ball (0 : Point d) ε, ∀ w,
        Matrix.toEuclideanLin (N z) (R w) = R (Matrix.toEuclideanLin (M (R.symm z)) w)) ∧
      LocalFlow S d L ε β N (R '' Ω) (F ∘ R.symm)
        (fun z ↦ -metricGradient N (F ∘ R.symm) z) J (R ∘ x) := by
  let A := Rotation.inverseMatrix R
  let N := fun z ↦ A.transpose * M (R.symm z) * A
  have hN (z) (_ : z ∈ Metric.ball (0 : Point d) ε) (w) :
      toEuclideanLin (N z) (R w) = R (toEuclideanLin (M (R.symm z)) w) :=
    Rotation.conjugate_action R _ _
  have hy : MapsTo (R ∘ x) J (R '' Ω) := fun _ ht ↦ mem_image_of_mem R (hf.range ht)
  have hball : MapsTo R.symm (Metric.ball (0 : Point d) ε) (Metric.ball 0 ε) := by
    intro z hz
    simpa only [Metric.mem_ball, dist_zero_right, R.symm.norm_map] using hz
  have hinv : MapsTo R.symm (R '' Ω) Ω := by
    rintro _ ⟨z, hz, rfl⟩
    rwa [R.symm_apply_apply]
  obtain ⟨hann, hd, _⟩ := Rotation.rotate S d L ε β M Ω F X J x hf R (R ∘ x) hy
    (fun _ _ ↦ rfl) (F ∘ R.symm) (fun _ _ ↦ rfl) N hN
  refine ⟨N, hN, {
    hL := hf.hL
    hε := hf.hε
    hβ := hf.hβ
    continuousM := (continuousOn_const.mul
      (hf.continuousM.comp R.symm.continuous.continuousOn hball)).mul continuousOn_const
    definableM := Rotation.conjugate_def hf.definableM R A
    metric := fun z hz ↦ Rotation.conjugate_metric R (hf.metric _ (hball hz)).1
      (hf.metric _ (hball hz)).2
    annular := hann
    domain := ?_
    openDomain := R.toHomeomorph.isOpenMap _ hf.openDomain
    definableDomain := rotate_defSet hf.definableDomain R
    regular := hf.regular.comp R.symm.contDiff.contDiffOn hinv
    bounded := hf.bounded.subset ?_
    definableF := rotate_defScalar hf.definableF R
    field := fun _ _ ↦ rfl
    interval := hf.interval
    path := R.contDiff.comp_contDiffOn hf.path
    range := hy
    flow := hd
    endpoint := ?_ }⟩
  · rintro _ ⟨z, hz, rfl⟩
    simpa only [Metric.mem_ball, dist_zero_right, R.norm_map] using hf.domain hz
  · rintro _ ⟨z, hz, rfl⟩
    exact mem_image_of_mem F (hinv hz)
  · intro δ hδ
    obtain ⟨s, hs, ht⟩ := hf.endpoint δ hδ
    refine ⟨s, hs, fun t ht' hst ↦ ?_⟩
    simpa only [Function.comp_apply, R.norm_map] using ht t ht' hst

#print axioms rotate_local

open NormalChart

/-- Theorem 2.22 (nri:block), eq:return-graph in the rotated coordinates.
The metric from Proposition 2.52 agrees on the graph with the one supplied
by the rotated local flow. -/
theorem RankChart.rotated_metric {S : OMinimal} {m : ℕ} {k p : ℕ+} {ε : ℝ} {β : ℚ}
    {M : Point (dim m k) → Mat (dim m k)} {J : Set ℝ} {x : ℝ → Point (dim m k)}
    {𝓕 : Set (Set ℝ)} {A : Set (Point (dim m k))}
    (C : RankChart S m k p ε β M J x 𝓕 A) {N : Point (dim m k) → Mat (dim m k)}
    (hn : ∀ z ∈ Metric.ball (0 : Point (dim m k)) ε, ∀ w,
      toEuclideanLin (N z) (C.R w) = C.R (toEuclideanLin (M (C.R.symm z)) w)) :
    EqOn C.M (N ∘ C.P) C.U := by
  intro u hu
  apply toEuclideanLin.injective
  apply LinearMap.ext
  intro v
  obtain ⟨w, rfl⟩ := C.R.surjective v
  exact (C.metric_eq u hu w).trans (hn _ (C.position.2.2 hu) w).symm

#print axioms RankChart.rotated_metric

end DefinableGradient
