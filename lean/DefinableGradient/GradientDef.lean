module

public import DefinableGradient.Quantifiers
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Definability of the Euclidean gradient

Lemma 7.2 (lem:open-cluster). At each point of the open domain we test
directional derivatives along coordinate lines. All function values in the
test come from the restricted scalar graph.
-/

@[expose] public section
noncomputable section
open Set WithLp Filter Topology
open scoped RealInnerProductSpace
namespace DefinableGradient
open Minimum OMinimal Formula

namespace GradientGraph
variable {n k : ℕ} {S : OMinimal} {F : Point n → ℝ} {D : Set (Point n)}

/-- Lemma 7.2 (lem:open-cluster), the secant test on a line through x in
direction e. Only values in D enter the formula. -/
def line (D : Set (Point n)) (F : Point n → ℝ) (x e : Point n) (u l : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t v : ℝ,
    (x + t • e ∈ D ∧ v = F (x + t • e)) → Arc.estimate 0 u l ε δ t v

/-- Lemma 7.2 (lem:open-cluster), the denominator-free secant estimate
is a Boolean combination of polynomial inequalities. -/
theorem estimate_test (S : OMinimal) {u l ε δ t v : Point k → ℝ}
    (hu : Term u) (hl : Term l) (he : Term ε) (hd : Term δ) (ht : Term t) (hv : Term v) :
    Test S (fun z ↦ Arc.estimate 0 (u z) (l z) (ε z) (δ z) (t z) (v z)) := by
  simp only [Arc.estimate, sub_zero]
  exact both (ht.eq (Formula.const 0) S).neg
    (both (ht.sq.lt hd.sq S) (((hv.sub hu).sub (ht.mul hl)).sq.lt (he.mul ht).sq S))

/-- Lemma 7.2 (lem:open-cluster), quantifying over the tolerance, radius,
line parameter and scalar graph value yields a definable test. -/
theorem line_test (hk : 0 < k) (hn : 0 < n) (hf : S.DefScalar D F)
    {x : Point k → Point n} {u l : Point k → ℝ}
    (hx : Tuple x) (e : Point n) (hu : Term u) (hl : Term l) :
    Test S (fun z ↦ line D F (x z) e (u z) (l z)) := by
  unfold line
  apply all_reals hk
  apply both ((Formula.const 0).lt (second k 1 0) S)
  apply exists_real (Nat.succ_pos _)
  apply Test.conj ((Formula.const 0).lt (second (k + 1) 1 0) S)
  apply all_reals (Nat.succ_pos _)
  apply all_reals (Nat.succ_pos _)
  have ht := (second (k + 1 + 1) 1 0).lift 1
  have hv := second (k + 1 + 1 + 1) 1 0
  have hy := (((hx.lift 1).lift 1).lift 1).lift 1
  apply both
  · apply scalar hf (Nat.succ_pos _) hn _ hv
    intro i
    exact (hy i).add (ht.mul (Formula.const (e i)))
  · exact estimate_test S ((((hu.lift 1).lift 1).lift 1).lift 1)
      ((((hl.lift 1).lift 1).lift 1).lift 1)
      ((((second k 1 0).lift 1).lift 1).lift 1) (((second (k + 1) 1 0).lift 1).lift 1)
      ht hv

/-- Lemma 7.2 (lem:open-cluster), openness permits shrinking the secant
radius to ensure the entire line segment remains inside the scalar domain. -/
theorem line_iff (ho : IsOpen D) {x : Point n} (hx : x ∈ D) (e : Point n) (l : ℝ) :
    line D F x e (F x) l ↔ HasDerivAt (fun t : ℝ ↦ F (x + t • e)) l 0 := by
  let f := fun t : ℝ ↦ F (x + t • e)
  have h0 : f 0 = F x := by simp [f]
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro h ε he
    obtain ⟨δ, hd, hg⟩ := h ε he
    have hc : Continuous (fun t : ℝ ↦ x + t • e) := continuous_const.add
      (continuous_id.smul continuous_const)
    have hn : (fun t : ℝ ↦ x + t • e) ⁻¹' D ∈ 𝓝 0 :=
      (ho.preimage hc).mem_nhds (by simpa using hx)
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hn
    refine ⟨min δ r, lt_min hd hr, ?_⟩
    intro t ht hdist
    have ht' : x + t • e ∈ D := hsub (Metric.mem_ball.mpr (lt_min_iff.mp hdist).2)
    have hest : Arc.estimate 0 (f 0) l ε δ t (f t) := by
      rw [h0]
      exact hg _ _ ⟨ht', rfl⟩
    exact (Arc.estimate_iff f 0 l t he hd).mp hest (mem_compl_singleton_iff.mp ht)
      (lt_min_iff.mp hdist).1
  · intro h ε he
    obtain ⟨δ, hd, hg⟩ := h ε he
    refine ⟨δ, hd, ?_⟩
    rintro t _ ⟨_, rfl⟩
    rw [← h0]
    exact (Arc.estimate_iff f 0 l t he hd).mpr fun ht ↦ hg (mem_compl_singleton_iff.mpr ht)

/-- Lemma 7.2 (lem:open-cluster), on the i-th coordinate line the chain
rule identifies the derivative with the i-th gradient coordinate. -/
theorem coordinate {x : Point n} (hd : DifferentiableAt ℝ F x) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ F (x + t • EuclideanSpace.single i 1))
      (gradient F x i) 0 := by
  let e : Point n := EuclideanSpace.single i 1
  have he : HasDerivAt (fun t : ℝ ↦ x + t • e) e 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x
  have hF : HasFDerivAt F (InnerProductSpace.toDual ℝ _ (gradient F x)) (x + (0 : ℝ) • e) := by
    rw [zero_smul, add_zero]
    exact hd.hasGradientAt.hasFDerivAt
  apply (hF.comp_hasDerivAt 0 he).congr_deriv
  change ⟪gradient F x, EuclideanSpace.single i 1⟫ = gradient F x i
  rw [EuclideanSpace.inner_single_right]
  simp

#print axioms line
#print axioms estimate_test
#print axioms line_test
#print axioms line_iff
#print axioms coordinate

end GradientGraph

/-- Lemma 7.2 (lem:open-cluster), the gradient of a definable C¹ potential
is definable on its open domain D. -/
theorem gradient_def (S : OMinimal) {n : ℕ+} {D : Set (Point n)} (ho : IsOpen D)
    {F : Point n → ℝ} (hc : ContDiffOn ℝ 1 F D) (hf : S.DefScalar D F) :
    S.DefMap D (gradient F) := by
  let x := fstCoord n.val n.val
  let y := last n.val n.val
  have htest : Test S (fun z ↦ ∃ u : ℝ, (x z ∈ D ∧ u = F (x z)) ∧
      ∀ i : Fin n, GradientGraph.line D F (x z) (EuclideanSpace.single i 1) u (y z i)) := by
    apply exists_real (Nat.add_pos_left n.pos n.val)
    apply (scalar hf (Nat.succ_pos _) n.pos ((first n.val n.val).lift 1)
      (second (n.val + n.val) 1 0)).conj
    apply Test.all
    intro i
    exact GradientGraph.line_test (Nat.succ_pos _) n.pos hf ((first n.val n.val).lift 1)
      (EuclideanSpace.single i 1) (second (n.val + n.val) 1 0) ((second n.val n.val i).lift 1)
  apply map_of_test
  apply iff_test htest
  intro z
  have hdiff (hx : x z ∈ D) : DifferentiableAt ℝ F (x z) :=
    (hc.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds hx)
  constructor
  · rintro ⟨_, ⟨hx, rfl⟩, hp⟩
    refine ⟨hx, PiLp.ext fun i ↦ ?_⟩
    exact ((GradientGraph.line_iff ho hx _ _).mp (hp i)).unique
      (GradientGraph.coordinate (hdiff hx) i)
  · rintro ⟨hx, he⟩
    refine ⟨_, ⟨hx, rfl⟩, fun i ↦ ?_⟩
    change y z = gradient F (x z) at he
    rw [he]
    exact (GradientGraph.line_iff ho hx _ _).mpr (GradientGraph.coordinate (hdiff hx) i)

#print axioms gradient_def

end DefinableGradient

