module

public import DefinableGradient.Minimum

/-!
# Vertical sections of definable sets

Coordinate lemmas for Lemma 2.30 (lem:complete). The last coordinate is a real
number, including when the first factor has dimension zero.
-/

@[expose] public section
noncomputable section
open Set WithLp
namespace DefinableGradient
open Minimum OMinimal

/-- Lemma 2.30 (lem:complete), splitting off the final real coordinate. -/
def splitHomeo (m : ℕ) : (Point m × ℝ) ≃ₜ Point (m + 1) where
  toFun p := concatenate p.1 (singletonCoord p.2)
  invFun z := (fstCoord m 1 z, z ((0 : Fin 1).natAdd m))
  left_inv p := by
    apply Prod.ext
    · exact fstCoord_concat _ _
    · exact Fin.append_right _ _ (0 : Fin 1)
  right_inv z := by
    ext i
    cases i using Fin.addCases with
    | left i => exact Fin.append_left _ _ i
    | right i =>
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      exact Fin.append_right _ _ (0 : Fin 1)
  continuous_toFun := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) ↦ ℝ)).comp
    apply continuous_pi
    intro i
    cases i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      exact (PiLp.continuous_apply _ _ i).comp continuous_fst
    | right i =>
      simp only [Fin.append_right]
      exact continuous_snd
  continuous_invFun := by
    apply Continuous.prodMk
    · apply (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp
      exact continuous_pi (fun i ↦ PiLp.continuous_apply _ _ (i.castAdd 1))
    · exact PiLp.continuous_apply _ _ _

/-- Lemma 2.30 (lem:complete), forward map in coordinates. -/
@[simp] theorem splitHomeo_apply (m : ℕ) (p : Point m × ℝ) :
    splitHomeo m p = concatenate p.1 (singletonCoord p.2) := rfl

/-- Lemma 2.30 (lem:complete), vertical slices are finite unions of convex sets.
Adjoin a leading scalar, equate it to the last coordinate, fix the base by
polynomial tests, and apply condition 1.4(v) after projection. -/
theorem vertical_def {m : ℕ} (S : OMinimal) {E : Set (Point (m + 1))}
    (he : S.DefSet E) (x : Point m) :
    FiniteConvexUnion {t : ℝ | concatenate x (singletonCoord t) ∈ E} := by
  let A := Set.image2 concatenate (univ : Set (Point 1)) E
  let i₀ := (0 : Fin 1).castAdd (m + 1)
  let j₀ := ((0 : Fin 1).natAdd m).natAdd 1
  let idx := fun i : Fin m ↦ (i.castAdd 1).natAdd 1
  let B := {z ∈ A | z i₀ = z j₀ ∧ ∀ i : Fin m, z (idx i) = x i}
  have hA : Test S (fun z ↦ z ∈ A) := by
    have hu : univ ∈ S.sets 1 Nat.one_pos := by
      simpa using S.polynomial Nat.one_pos 0 univ convex_univ
    exact (S.defSet_pos (n := 1 + (m + 1)) (by omega) _).mpr
      (S.product _ _ hu ((S.defSet_pos (Nat.succ_pos _) _).mp he))
  have hfix : Test S (fun z ↦ ∀ i : Fin m, z (idx i) = x i) := by
    apply Test.all
    intro i
    have hn : 0 < 1 + (m + 1) := by omega
    apply (S.defSet_pos hn _).mpr
    simpa using S.polynomial hn (MvPolynomial.X (idx i)) {x i} (convex_singleton _)
  have hB : S.DefSet B := hA.conj ((Test.cmp S i₀ j₀).2.conj hfix)
  have hproj := S.project (n := 1) (m := m + 1) hB
  have eq : {t : ℝ | concatenate x (singletonCoord t) ∈ E} =
      singletonCoord ⁻¹' (fstCoord 1 (m + 1) '' B) := by
    ext t
    constructor
    · intro ht
      let y := concatenate x (singletonCoord t)
      refine ⟨concatenate (singletonCoord t) y, ⟨?_, ?_, ?_⟩, fstCoord_concat _ _⟩
      · exact Set.mem_image2.mpr ⟨_, mem_univ _, y, ht, rfl⟩
      · simp [i₀, j₀, y, concatenate, singletonCoord, Fin.append_left, Fin.append_right]
      · intro i
        simp [idx, y, concatenate, Fin.append_left, Fin.append_right]
    · rintro ⟨z, ⟨ha, hz, hx⟩, ht⟩
      obtain ⟨u, _, y, hy, rfl⟩ := Set.mem_image2.mp ha
      rw [fstCoord_concat] at ht
      subst u
      simp only [i₀, j₀, idx, concatenate, singletonCoord, ofLp_toLp,
        Fin.append_left, Fin.append_right] at hz hx
      have heq : concatenate x (singletonCoord t) = y := by
        ext i
        cases i using Fin.addCases with
        | left i =>
          exact (Fin.append_left _ _ i).trans (hx i).symm
        | right i =>
          have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
          subst i
          exact (Fin.append_right _ _ (0 : Fin 1)).trans hz
      change concatenate x (singletonCoord t) ∈ E
      rwa [heq]
  rw [eq]
  exact S.line ((S.defSet_pos Nat.one_pos _).mp hproj)

#print axioms splitHomeo
#print axioms splitHomeo_apply
#print axioms vertical_def

end DefinableGradient
