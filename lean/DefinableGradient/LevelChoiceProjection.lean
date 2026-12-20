module

public import DefinableGradient.LevelChoiceEnergy

/-! # Definable projection and derivative equations -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.Choice
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Level) {n : ℕ}

/-- Lemma 3.21 (lem:level-choice, eq:full-projection), polynomial
tests for the two possible projections, restricted to K. -/
theorem projection_test {u v w : Point n → Point C.k} (hn : 0 < n)
    (hu : Tuple u) (hv : Tuple v) (hw : Tuple w) :
    Test C.S (fun x ↦ u x ∈ C.K ∧ w x = toEuclideanLin (C.proj (u x)) (v x)) := by
  have hK := hu.mem hn C.k.pos C.compact.2.2
  rcases C.projection with h | h
  · apply iff_test (hK.conj (hw.eq hv C.S))
    intro x
    exact and_congr_right fun hx ↦ by rw [h _ hx,Rotation.act_one]
  · have ht : Tuple (fun x ↦ ⟪u x,v x⟫ • u x) :=
      fun i ↦ (ProfileJet.inner_term hu hv).mul (hu i)
    apply iff_test (hK.conj (hw.eq (hv.sub ht) C.S))
    intro x
    apply and_congr_right
    intro hx
    rw [(h _ hx).2,map_sub,LinearMap.sub_apply,Rotation.act_one]
    change _ ↔ w x = v x - chartAction _ (v x)
    rw [Foot.tensor_action]

/-- Lemma 3.21 (lem:level-choice), projections from (u,b,c). -/
theorem blocks {m k : ℕ} {p : Point n → Point (k + (m + k))} (hp : Tuple p) :
    Tuple (fun x ↦ (coordinates m k (p x)).1) ∧
    Tuple (fun x ↦ (coordinates m k (p x)).2.1) ∧
    Tuple (fun x ↦ (coordinates m k (p x)).2.2) :=
  ⟨fun i ↦ hp (i.castAdd (m+k)),fun i ↦ hp ((i.castAdd k).natAdd k),
    fun i ↦ hp ((i.natAdd m).natAdd k)⟩

/-- Lemma 3.21 (lem:level-choice, eq:full-derivatives), test the
triple equations after clearing the positive width. -/
theorem derivative_test {u : Point n → Point C.k} {p : Point n → Point (size C)}
    {g : Point n → Point (C.m.val + C.k.val)} {a : Point n → ℝ}
    (hn : 0 < n) (hu : Tuple u) (hp : Tuple p) (hg : Tuple g) (ha : Term a) :
    Test C.S (fun x ↦ let b := coordinates C.m C.k (p x)
      b.1 = u x ∧ b.2.1 = fstCoord C.m C.k (g x) ∧ u x ∈ C.K ∧
      a x • b.2.2 = toEuclideanLin (C.proj (u x)) (last C.m C.k (g x))) := by
  obtain ⟨h₁,h₂,h₃⟩ := blocks (m := C.m.val) (k := C.k.val) hp
  have hf : Tuple (fun x ↦ fstCoord C.m C.k (g x)) := fun i ↦ hg (i.castAdd _)
  have hl : Tuple (fun x ↦ last C.m C.k (g x)) := fun i ↦ hg (i.natAdd _)
  exact (h₁.eq hu C.S).conj ((h₂.eq hf C.S).conj
    (projection_test C hn hu hl (fun i ↦ ha.mul (h₃ i))))

#print axioms projection_test
#print axioms blocks
#print axioms derivative_test

end DefinableGradient.Levels.Choice
