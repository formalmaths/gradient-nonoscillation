module

public import DefinableGradient.RankExact
public import DefinableGradient.GraphLift
public import DefinableGradient.GraphChart
public import DefinableGradient.BlockRotate

/-! # Constructing the frame input at the first failing rank -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient
open NormalChart Time Blocks
namespace ExactGraph
variable {S : OMinimal} {m : ℕ} {k : ℕ+} {J : Set ℝ} {x : ℝ → Point (dim m k)}
  {𝓕 : Set (Set ℝ)} {A : Set (Point (dim m k))} (C : ExactGraph S m k J x 𝓕 A)
  {L ε : ℝ} {β : ℚ} {M : Point (dim m k) → Mat (dim m k)} {Ω : Set (Point (dim m k))}
  {F : Point (dim m k) → ℝ} {X : Point (dim m k) → Point (dim m k)}

/-- Proposition 2.52 (nri:s2:blocks). The matrix E inserts the vertical coordinates. -/
def insertion (m : ℕ) (k : ℕ+) : Matrix (Fin (m + k.val)) (Fin k) ℝ :=
  Matrix.toEuclideanLin.symm {
    toFun := fun v ↦ concatenate (0 : Point m) v
    map_add' := fun u v ↦ by rw [GraphLift.cat_add, zero_add]
    map_smul' := fun a v ↦ by
      apply PiLp.ext
      intro i
      cases i using Fin.addCases <;>
        simp [concatenate, Fin.append_left, Fin.append_right] }

theorem insertion_eq (m : ℕ) (k : ℕ+) (v : Point k) :
    Matrix.toEuclideanLin (insertion m k) v = concatenate (0 : Point m) v := by
  rw [insertion, LinearEquiv.apply_symm_apply]
  rfl

/-- Proposition 2.52 (nri:s2:blocks), the full graph Γ. -/
def Γ (z : Point m) := concatenate z (C.h z)

theorem shifted (t : ℝ) (ht : t ∈ J) :
    (C.R ∘ x) t = C.Γ (C.b t) + concatenate (0 : Point m) (C.w t) := by
  rw [Γ, GraphLift.cat_add, add_zero]
  exact C.vertical t ht

/-- Proposition 2.52 (nri:s2:blocks), prepare every hypothesis of Lemma 2.46.
The metric is conjugated by the rotation chosen by the minimal graph. -/
theorem frame_input (hf : LocalFlow S (dim m k) L ε β M Ω F X J x) :
    ∃ G : Point (m + k.val) → Mat (m + k.val),
    (∀ z ∈ Metric.ball (0 : Point (dim m k)) ε, ∀ w,
      Matrix.toEuclideanLin (G z) (C.R w) = C.R (Matrix.toEuclideanLin (M (C.R.symm z)) w)) ∧
    FrameData S m k L ε β (Metric.ball 0 ε) G J C.𝓓 C.b C.h C.Γ
      (C.Γ ⁻¹' Metric.ball 0 ε) (G ∘ C.Γ) (insertion m k) := by
  obtain ⟨G, hg, hflow⟩ := rotate_local hf C.R
  exact ⟨G, hg, hflow.hL, hflow.hε.1, hflow.hβ, rfl, hflow.continuousM,
    hflow.definableM, hflow.metric, hflow.annular, C.original.toIsTimeFilter, C.limitB,
    C.complete, C.definable, C.lipschitz, C.zero, fun _ ↦ rfl, rfl,
    fun _ _ ↦ rfl, insertion_eq m k⟩

#print axioms insertion_eq
#print axioms shifted
#print axioms frame_input
end ExactGraph
end DefinableGradient
