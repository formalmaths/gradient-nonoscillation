module

public import DefinableGradient.Reference
public import DefinableGradient.DefinableProjection
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-! # Euclidean conventions and the profile definitions of sections 2 and 3 -/
@[expose] public section
noncomputable section
open Set
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient

/-- Definition 2.3(ii) (def:euclidean). The simultaneous unit inequalities
are the maximum condition since j is positive. -/
def multilinearSize {j : ℕ+} {m k : ℕ}
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin j ↦ Point m) (Point k)) : ℝ :=
  sSup ((fun w ↦ ‖T w‖) '' {w | ∀ i, ‖w i‖ ≤ 1})

/-- Definition 2.3(iv) (def:euclidean). The output uses the L² operator norm. -/
def matrixDerivativeSize {m a b : ℕ}
    (T : Point m →ₗ[ℝ] Matrix (Fin a) (Fin b) ℝ) : ℝ :=
  sSup ((fun w ↦ ‖T w‖) '' Metric.closedBall 0 1)

/-- Definition 2.3(v) (def:euclidean), on nonempty subsets. -/
theorem euclidean_distance {m : ℕ} (u : Point m) (E : Set (Point m)) (h : E.Nonempty) :
    Metric.infDist u E = sInf ((fun v ↦ ‖u - v‖) '' E) := by
  apply le_antisymm
  · refine le_csInf (h.image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    change Metric.infDist u E ≤ ‖u - v‖
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hv
  · by_contra! hl
    obtain ⟨z, hz, hlt⟩ := (Metric.infDist_lt_iff h).mp hl
    have hb : BddBelow ((fun v ↦ ‖u - v‖) '' E) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨v, _, rfl⟩
      exact norm_nonneg _
    rw [dist_eq_norm] at hlt
    exact hlt.not_ge (csInf_le hb ⟨z, hz, rfl⟩)

/-- Definition 2.3(vi) (def:euclidean). -/
def Symmetric {m : ℕ} (A : Mat m) : Prop := A = A.transpose

/-- Definition 3.1 (def:access), on a late domain D, for a positive width a. -/
def Access {m : ℕ} (J : Set ℝ) (𝓓 : Set (Set ℝ)) (D : Set ℝ) (B : ℝ → Point m)
    (ρ : ℝ → ℝ) (a : Point m → ℝ) : Prop :=
  ∃ l h : ℝ, 0 < l ∧ 0 < h ∧ l < h ∧
    Time.Recurrent J 𝓓 {t ∈ D | l * a (B t) ≤ ρ t ∧ ρ t ≤ h * a (B t)}

/-- Definition 3.3 (def:base-family), with the standing conditions on the base. -/
structure CompleteOpenFamily {m : ℕ+} (S : OMinimal) (U : Set (Point m))
    (𝓣 : Set (Set (Point m))) : Prop where
  openBase : IsOpen U
  base : S.DefSet U
  members : ∀ V ∈ 𝓣, V ⊆ U ∧ S.DefSet V
  full : ∀ V ∈ 𝓣, dimension V = (m.val : EReal)
  supersets : ∀ E ∈ 𝓣, ∀ F ∈ 𝓣, ∀ D ⊆ U, S.DefSet D → E ∩ F ⊆ D → D ∈ 𝓣
  choice : ∀ E ⊆ U, S.DefSet E → E ∈ 𝓣 ∨ U \ E ∈ 𝓣

section Uniform
variable {m : ℕ+} {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (𝓣 : Set (Set (Point m))) (D : Set (Point (m.val + n)))
variable (f : Point (m.val + n) → Y)

/-- Definition 3.4(i) (def:uniform), with nonnegative comparison function on D. -/
def FamilyLittleO (g : Point (m.val + n) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓣, ∀ x ∈ D, OMinimal.fstCoord m n x ∈ V → ‖f x‖ ≤ ε * g x

/-- Definition 3.4(ii) (def:uniform). -/
def FamilyBigO (g : Point (m.val + n) → ℝ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∃ V ∈ 𝓣, ∀ x ∈ D, OMinimal.fstCoord m n x ∈ V → ‖f x‖ ≤ L * g x

/-- Definition 3.4(iii) (def:uniform). L is independent of ε. -/
def FamilyMixed (g h : Point (m.val + n) → ℝ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓣, ∀ x ∈ D,
    OMinimal.fstCoord m n x ∈ V → ‖f x‖ ≤ L * g x + ε * h x

/-- Definition 3.4(iv) (def:uniform). -/
def FamilyDifference (h : Point (m.val + n) → Y) (g : Point (m.val + n) → ℝ) : Prop :=
  FamilyLittleO (n := n) 𝓣 D (f - h) g

/-- Definition 3.4(v) (def:uniform). -/
def FamilyLimit (p : Y) : Prop :=
  FamilyLittleO (n := n) 𝓣 D (fun x ↦ f x - p) (fun _ ↦ 1)

end Uniform

/-- Definition 3.9 (def:packet), on an open definable domain. -/
def Packet {m p : ℕ+} (S : OMinimal) (V : Set (Point m)) (j : Point m → Point p) : Prop :=
  Bornology.IsBounded (j '' V) ∧ ContDiffOn ℝ 1 j V ∧ S.DefMap V j

/-- Definition 3.18 (def:profile-lex), indices shifted to start at zero. -/
def ProfileLex {n : ℕ} (v w : Point n) : Prop :=
  v = w ∨ ∃ i, v i < w i ∧ ∀ j, j < i → v j = w j

/-- Definition 3.31 (def:profile-arc), for s strictly below t. -/
def ProfileTrajectory {m k : ℕ+} (D : Set (Point m × Point k))
    (Y : Point m × Point k → Point m) (Z : Point m × Point k → Point k)
    (V : Set (Point m)) (s t : ℝ) (γ : ℝ → Point m × Point k) : Prop :=
  MapsTo γ (Icc s t) D ∧ ContDiffOn ℝ 1 γ (Icc s t) ∧
  MapsTo γ (Icc s t) (V ×ˢ univ) ∧
  ∀ b ∈ Ioo s t, HasDerivAt γ (Y (γ b), Z (γ b)) b

/-- Definition 3.34 (def:s3-pieces), for a finite state partition. -/
def PieceBlocks {d : ℕ+} (J : Set ℝ) (x : ℝ → Point d)
    (𝓐 : Set (Set (Point d))) (l : ℕ+) : Set (Set ℝ) :=
  {I | Blocks.IsBlock J I ∧ I ⊆ J ∧ ∃ P ∈ Blocks.Part I,
    P.Finite ∧ P.ncard ≤ l.val ∧ (∀ Z ∈ P, Convex ℝ Z) ∧
      ∀ Z ∈ P, ∃ A ∈ 𝓐, x '' Z ⊆ A}

#print axioms euclidean_distance
end DefinableGradient
