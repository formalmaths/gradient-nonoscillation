module
public import DefinableGradient.Definitions


/-! # Projection and inverse images used by Lemma 2.32 -/
@[expose] public section
open Set WithLp
noncomputable section
namespace DefinableGradient.OMinimal

variable {n m : ℕ} (S : OMinimal)

/-- Definition 2.1 (def:point), both subsets of the point are definable. -/
theorem all_zero (A : Set (Point 0)) : S.DefSet A := by
  rw [S.defSet_zero]
  exact A.eq_empty_or_nonempty.imp_right Set.Nonempty.eq_univ

/-- Definition 1.4(iv) (definition:o-minimal-structure), iterate the final projection. -/
def fstCoord (n m : ℕ) (x : Point (n + m)) : Point n :=
  toLp 2 fun i : Fin n ↦ x (i.castAdd m)

/-- Definition 1.4(iii) (definition:o-minimal-structure). -/
theorem fstCoord_concat (x : Point n) (y : Point m) :
    fstCoord n m (concatenate x y) = x := by
  ext i
  exact Fin.append_left _ _ i

/-- Definition 1.4(iv) (definition:o-minimal-structure), projection of an arbitrary
finite block of terminal coordinates, including a zero-dimensional base. -/
theorem project {A : Set (Point (n + m))} (h : S.DefSet A) :
    S.DefSet (fstCoord n m '' A) := by
  induction m with
  | zero =>
    have he : fstCoord n 0 = id := by funext x; rfl
    rwa [he, image_id]
  | succ k ih =>
    by_cases hn : 0 < n
    · have hnk : 0 < n + k := by omega
      have hd : S.DefSet (dropLast '' A) :=
        (S.defSet_pos hnk _).mpr (S.projection hnk
          ((S.defSet_pos (Nat.succ_pos _) _).mp h))
      have hp := ih hd
      rw [image_image] at hp
      exact hp
    · obtain rfl : n = 0 := by omega
      exact S.all_zero _

/-- Definition 1.5 (definition:definable-function), recover the domain from the graph. -/
theorem domain {U : Set (Point n)} {f : Point n → Point m} (hf : S.DefMap U f) :
    S.DefSet U := by
  unfold DefMap at hf
  have hp := S.project (n := n) (m := m) hf
  simpa only [image_image, fstCoord_concat, image_id'] using hp

/-- Lemma 2.32 (lem:observation), the inverse image of an open ball is definable.
Intersect the graph with a polynomial sublevel, then project. -/
theorem defSet_ball_preimage {U : Set (Point n)} {f : Point n → Point m}
    (hf : S.DefMap U f) (v : Point m) (ε : ℝ) (hε : 0 < ε) :
    S.DefSet (U ∩ f ⁻¹' Metric.ball v ε) := by
  by_cases hn : 0 < n
  · let p : MvPolynomial (Fin (n + m)) ℝ :=
      ∑ i : Fin m, (MvPolynomial.X (i.natAdd n) - MvPolynomial.C (v i)) ^ 2
    let B := {y : Point (n + m) | MvPolynomial.eval y.ofLp p ∈ Iio (ε ^ 2)}
    have hb (x : Point n) :
        concatenate x (f x) ∈ B ↔ f x ∈ Metric.ball v ε := by
      change MvPolynomial.eval (Fin.append x.ofLp (f x).ofLp) p < ε ^ 2 ↔ _
      rw [Metric.mem_ball, dist_eq_norm, vector_norm_eq, Real.sqrt_lt' hε]
      simp [p, map_sum, Fin.append_right]
    have hnm : 0 < n + m := by omega
    let G := (fun x ↦ concatenate x (f x)) '' U
    have hB : B ∈ S.sets _ hnm := S.polynomial hnm p _ (convex_Iio _)
    have hG : G ∈ S.sets _ hnm := (S.defSet_pos hnm _).mp hf
    have hd := (S.defSet_pos hnm _).mpr (S.boolean hnm hG hB).1
    have he : fstCoord n m '' (G ∩ B) = U ∩ f ⁻¹' Metric.ball v ε := by
      ext x
      constructor
      · rintro ⟨_, ⟨⟨y, hy, rfl⟩, hby⟩, rfl⟩
        rw [fstCoord_concat]
        exact ⟨hy, (hb y).mp hby⟩
      · rintro ⟨hx, hfx⟩
        exact ⟨_, ⟨⟨x, hx, rfl⟩, (hb x).mpr hfx⟩, fstCoord_concat _ _⟩
    rw [← he]
    exact S.project hd
  · obtain rfl : n = 0 := by omega
    exact S.all_zero _

#print axioms all_zero
#print axioms fstCoord_concat
#print axioms project
#print axioms domain
#print axioms defSet_ball_preimage

end DefinableGradient.OMinimal
