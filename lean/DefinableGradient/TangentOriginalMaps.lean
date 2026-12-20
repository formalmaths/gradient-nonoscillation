module

public import DefinableGradient.TangentOriginalFlow
public import DefinableGradient.GraphDirection
public import DefinableGradient.AmbientMetric

/-! # The two normalized definable observations including their zero sets -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.Observations.Tangent
open Time Formula Minimum OMinimal

/-- Corollary 8.7 (nri:unit-tangent), eq:obs-unit and eq:obs-secant.
Include the original zero branch in the normalization of a definable
observation. -/
theorem normalize {S : OMinimal} {m n : ℕ+} {U : Set (Point m)} {f : Point m → Point n}
    (hf : S.DefMap U f) : S.DefMap U (unitMap ∘ f) := by
  let a := fstCoord m.val n.val
  let b := last m.val n.val
  have hk := Nat.add_pos_left m.pos n.val
  have hb := graph (graph_unit_def hf) hk m.pos (first _ _) (second _ _)
  have h0 : Tuple (fun _ : Point (m.val+n.val) ↦ (0 : Point n)) := fun _ ↦ Formula.const 0
  have hz := (graph hf hk m.pos (first _ _) h0).conj ((second _ _).eq h0 S)
  apply map_of_test
  apply iff_test (hb.disj hz)
  intro t
  change (((a t ∈ U ∧ f (a t) ≠ 0) ∧ b t = unitMap (f (a t))) ∨
    ((a t ∈ U ∧ 0 = f (a t)) ∧ b t = 0)) ↔ a t ∈ U ∧ b t = unitMap (f (a t))
  by_cases h : f (a t) = 0
  · simp [h,unitMap]
  simp [h,Ne.symm h]

#print axioms normalize

/-- Corollary 8.7 (nri:unit-tangent), eq:obs-unit. Definability
of y ↦ unit(zY(y)) on the whole chart image. -/
theorem velocity_def {S : OMinimal} {n : ℕ+} {U : Set (Point n)}
    {f : Point n → Point n} (hf : S.DefMap U f) (z : ℝ) :
    S.DefMap U (fun y ↦ unitMap (z • f y)) := by
  apply normalize (f := fun y ↦ z • f y)
  let a := fstCoord n.val n.val
  let b := last n.val n.val
  let d := n.val+n.val
  have hd : 0 < d := Nat.add_pos_left n.pos _
  have h : Test S (fun t ↦ ∃ v : Point n, (a t ∈ U ∧ v = f (a t)) ∧ b t = z • v) := by
    apply exists_point hd n.pos
    apply Test.conj (graph hf (Nat.add_pos_left hd _) n.pos ((first _ _).lift _) (second _ _))
    exact ((second _ _).lift _).eq (fun i ↦ (Formula.const z).mul (second d n.val i)) S
  apply map_of_test
  apply iff_test h
  intro t
  constructor
  · rintro ⟨_,⟨hu,rfl⟩,he⟩
    exact ⟨hu,he⟩
  rintro ⟨hu,he⟩
  exact ⟨_,⟨hu,rfl⟩,he⟩

#print axioms velocity_def

/-- Corollary 8.7 (nri:unit-tangent), eq:obs-secant. Definability
of the normalized secant observation on the physical domain. -/
theorem secant_def {S : OMinimal} {n : ℕ+} {U : Set (Point n)} (hu : S.DefSet U)
    (q : Point n) (v : ℝ) :
    S.DefMap U (fun y ↦ unitMap (v • (q - y))) := by
  apply velocity_def (f := fun y ↦ q - y)
  apply map_of_test
  apply Test.conj ((first _ _).mem (Nat.add_pos_left n.pos _) n.pos hu)
  have hq : Tuple (fun _ : Point (n.val+n.val) ↦ q) := fun i ↦ Formula.const (q i)
  exact (second _ _).eq (hq.sub (first _ _)) S

#print axioms secant_def

end DefinableGradient.Observations.Tangent
