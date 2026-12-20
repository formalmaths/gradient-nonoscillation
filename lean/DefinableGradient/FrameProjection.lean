module

public import DefinableGradient.FrameProjected

/-! # Construction of the metric normal frame in Lemma 2.46 -/

@[expose] public section
noncomputable section
open Set WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder
namespace DefinableGradient.NormalChart
open Formula Minimum OMinimal

namespace FrameCalc
variable {m d r : ℕ} {𝓢 : OMinimal} {W : Set (Point m)}

/-- Lemma 2.46 (eq:chart:project), definability of the projection.
The inverse of g is taken only on the locus where its determinant is nonzero. -/
theorem projected_def {D : Point m → Matrix (Fin d) (Fin m) ℝ} {Z : Point m → Mat d}
    (V : Matrix (Fin d) (Fin r) ℝ) (hm : 0 < m) (hd : 0 < d) (hr : 0 < r)
    (hw : 𝓢.DefSet W) (hD : MDef 𝓢 W D) (hZ : MDef 𝓢 W Z)
    (hdet : ∀ u ∈ W, ((D u)ᵀ * Z u * D u).det ≠ 0) :
    MDef 𝓢 W (fun u ↦ projected (D u) (Z u) V) := by
  have hV := MDef.const hm hw V
  have hDZ := (hD.tr hm hd hm).mul hZ hm hm hd hd
  have hgi := (hDZ.mul hD hm hm hd hm).inv hm hm hdet
  have hB := hgi.mul (hDZ.mul hV hm hm hd hr) hm hm hm hr
  exact hV.sub (hD.mul hB hm hd hm hr) hm hd hr

/-- Lemma 2.46 (eq:chart:block), the orthonormal frame is the projected
frame multiplied by the positive inverse square root of its Gram matrix. -/
def normalized (R : Matrix (Fin d) (Fin r) ℝ) (Z : Mat d) :
    Matrix (Fin d) (Fin r) ℝ := R * CFC.sqrt (Rᵀ * Z * R)⁻¹

/-- Lemma 2.46 (eq:chart:block), the inverse square root keeps the
normal directions orthogonal and gives the identity as normal metric. -/
theorem normalized_identities {D : Matrix (Fin d) (Fin m) ℝ}
    {R : Matrix (Fin d) (Fin r) ℝ} {Z : Mat d}
    (ho : Dᵀ * Z * R = 0) (hg : (Rᵀ * Z * R).PosDef) :
    Dᵀ * Z * normalized R Z = 0 ∧ (normalized R Z)ᵀ * Z * normalized R Z = 1 := by
  unfold normalized
  constructor
  · rw [← Matrix.mul_assoc, ho, Matrix.zero_mul]
  · rw [Matrix.transpose_mul]
    simpa only [Matrix.mul_assoc] using inverse_sqrt_identity hg

/-- Lemma 2.46 (eq:chart:block), definability of the normalized matrix. -/
theorem normalized_def {R : Point m → Matrix (Fin d) (Fin r) ℝ} {Z : Point m → Mat d}
    (hm : 0 < m) (hd : 0 < d) (hr : 0 < r)
    (hR : MDef 𝓢 W R) (hZ : MDef 𝓢 W Z)
    (hg : ∀ u ∈ W, ((R u)ᵀ * Z u * R u).PosDef) :
    MDef 𝓢 W (fun u ↦ normalized (R u) (Z u)) := by
  have hG := ((hR.tr hm hd hr).mul hZ hm hr hd hd).mul hR hm hr hd hr
  exact hR.mul (hG.inverse_sqrt hm hr hg) hm hd hr hr

#print axioms projected_def
#print axioms normalized
#print axioms normalized_identities
#print axioms normalized_def
end FrameCalc
open FrameCalc

variable {𝓢 : OMinimal} {m : ℕ} {k : ℕ+} {L ε : ℝ} {β : ℚ}
    {𝔹 : Set (Point (m + k.val))} {M : Point (m + k.val) → Mat (m + k.val)}
    {J : Set ℝ} {𝓓 : Set (Set ℝ)} {b : ℝ → Point m} {h : Point m → Point k}
    {P : Point m → Point (m + k.val)} {𝓤 : Set (Point m)}
    {M₀ : Point m → Mat (m + k.val)} {E : Matrix (Fin (m + k.val)) (Fin k) ℝ}

/-- Lemma 2.46 (nri:s2:frame), eq:chart:project and eq:chart:block.
On the open base W, construct the definable metric orthonormal normal frame
using the projection and inverse square root from the paper. -/
theorem FrameData.project_frame (f : FrameData 𝓢 m k L ε β 𝔹 M J 𝓓 b h P 𝓤 M₀ E)
    (hm : 0 < m) {W : Set (Point m)} (hs : W ⊆ 𝓤) (ho : IsOpen W) (hd : 𝓢.DefSet W)
    (hp : ContDiffOn ℝ 1 P W) (hh : ContDiffOn ℝ 1 h W) (hP : 𝓢.DefMap W P)
    (hM : 𝓢.DefMap W (flatten ∘ M₀)) :
    ∃ N : Point m → Matrix (Fin (m + k.val)) (Fin k) ℝ, 𝓢.DefMap W (flatten ∘ N) ∧
      ∀ u ∈ W, (jacobian P u)ᵀ * M₀ u * N u = 0 ∧ (N u)ᵀ * M₀ u * N u = 1 := by
  let D := jacobian P
  let R := fun u ↦ projected (D u) (M₀ u) E
  let N := fun u ↦ normalized (R u) (M₀ u)
  have hd' := Nat.add_pos_right m k.pos
  have hpos (u) (hu : u ∈ W) : (M₀ u).PosDef := by
    rw [f.pullback u (hs hu)]
    exact (f.metric _ (show P u ∈ 𝔹 from f.base.subset (hs hu))).2
  have hdet (u) (hu : u ∈ W) : ((D u)ᵀ * M₀ u * D u).det ≠ 0 :=
    (gram_pos (D u) (M₀ u) (hpos u hu) (f.graph_direct ho hp hh u hu).1).det_pos.ne'
  have hD : MDef 𝓢 W D := RankAux.jacobian_def hd' ho hP hp
  have hR : MDef 𝓢 W R := projected_def E hm hd' k.pos hd hD hM hdet
  have hg (u) (hu : u ∈ W) : ((R u)ᵀ * M₀ u * R u).PosDef :=
    projected_gram (D u) (M₀ u) E (hpos u hu) (f.graph_direct ho hp hh u hu).2
  exact ⟨N, normalized_def hm hd' k.pos hR hM hg, fun u hu ↦ normalized_identities
    (projected_orthogonal (D u) (M₀ u) E (hdet u hu)) (hg u hu)⟩

#print axioms FrameData.project_frame

end DefinableGradient.NormalChart
