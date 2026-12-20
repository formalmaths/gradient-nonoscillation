module

public import DefinableGradient.WorkSquareRows

/-! # Restriction to a full level with controlled field errors -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkSquare
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Reserve) {z : Point C.m × Point C.k} {E : ℝ}

/-- Lemma 3.28 (lem:work-square, eq:work-cut), impose the observation
and velocity estimates on a single restriction of V. -/
theorem cut {B δ ε : ℝ} (hB : 0 < B) (hd : 0 < δ) (he : 0 < ε) :
    ∃ W ∈ C.T, W ⊆ C.V ∧ ∀ x ∈ C.visits W, x ∈ C.visits C.V ∧
      B * C.a x.1 * ‖fderiv ℝ C.j x.1‖ ≤ δ ∧
      max ‖C.Y x + toEuclideanLin (C.G x.1)⁻¹ (C.q x)‖ ‖C.a x.1 • C.Z x + C.A x‖ ≤
        ε * ‖C.A x‖ + C.L * C.a x.1 * C.p x := by
  obtain ⟨D,hD,hs,hj⟩ := slow_vector C (div_pos hd hB)
  obtain ⟨F,hF,hv⟩ := C.inequalities ε he
  have hf := C.family.inter_mem hD hF
  have hm := (C.family.members _ C.mem.1).1
  refine ⟨_,hf,inter_subset_left.trans hs,?_⟩
  intro x hx
  rw [C.restriction _ (C.family.members _ hf).1] at hx
  refine ⟨?_,?_,hv x ?_⟩
  · rw [C.restriction _ hm]
    exact ⟨hx.1,hs hx.2.1.1,hx.2.2⟩
  · rw [mul_assoc,mul_comm B]
    exact (le_div_iff₀ hB).mp (hj _ hx.2.1.1)
  · rw [C.restriction _ (C.family.members _ hF).1]
    exact ⟨hx.1,hx.2.1.2,hx.2.2⟩

/-- Lemma 3.28 (lem:work-square, eq:fixed-level-closure), the actual
point of the fiber and its energy belong to the prescribed domains. -/
theorem actual (hz : z ∈ C.visits C.V) (he : E = C.H z) :
    z ∈ C.DK ∧ z.1 ∈ C.V ∧ z.1 ∈ C.U ∧ (z.1, E) ∈ C.E ∧
    (z.1, E) ∈ C.levelsV ∧ C.data z ∈ C.fixed (z.1, E) := by
  have hv := (C.family.members _ C.mem.1).1
  rw [C.restriction _ hv] at hz
  have hy := hv hz.2.1
  have hu : z.2 ∈ C.fiber z.1 := by
    rw [C.fibers _ hy]
    exact ⟨hz.2.2,hz.1⟩
  have hE : (z.1,E) ∈ C.E := by
    rw [C.levels]
    exact ⟨hy,z.2,hu,he.symm⟩
  refine ⟨hz.1,hz.2.1,hy,hE,?_,?_⟩
  · rw [C.restrictedLevels]
    exact ⟨hE,hz.2.1,mem_univ _⟩
  · rw [C.fixedLevel _ hE]
    exact subset_closure ⟨by rw [C.triple _ hz.1]; exact hz.2.2,z.2,hu,he.symm,rfl⟩

#print axioms cut
#print axioms actual

end DefinableGradient.Levels.WorkSquare
