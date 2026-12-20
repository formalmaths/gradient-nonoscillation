module

public import DefinableGradient.FrameRegular
public import DefinableGradient.JetCramer

/-! # Cramer’s rule in the projection and inverse square root -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.NormalChart.FrameCalc
open Time Formula Minimum OMinimal

variable {m a : ℕ} {𝓢 : OMinimal} {W : Set (Point m)} {A : Point m → Mat a}

/-- Lemma 2.46 (nri:s2:frame, eq:chart:project). On the nonsingular
locus use the determinant and adjugate formula to define inversion. -/
theorem MDef.cramer (hA : MDef 𝓢 W A) (hm : 0 < m) (ha : 0 < a)
    (hdet : ∀ u ∈ W, (A u).det ≠ 0) : MDef 𝓢 W (fun u ↦ (A u)⁻¹) := by
  let x := fstCoord m (a * a)
  let y := last m (a * a)
  let d := m + a * a
  have hd : 0 < d := Nat.add_pos_left hm _
  have ht : Test 𝓢 (fun z ↦ ∃ v : Point (a * a), (x z ∈ W ∧ v = flatten (A (x z))) ∧
      (unflat a a v).det ≠ 0 ∧ y z = flatten (unflat a a v)⁻¹) := by
    apply exists_point hd (Nat.mul_pos ha ha)
    apply Test.conj (graph hA (Nat.add_pos_left hd _) hm ((first m (a * a)).lift _) (second _ _))
    exact ProfileJet.cramer_test 𝓢 (Terms.unpack (second d (a * a)))
      ((second m (a * a)).lift (a * a))
  apply map_of_test
  apply iff_test ht
  intro z
  constructor
  · rintro ⟨_, ⟨hx, rfl⟩, _, he⟩
    rw [unflat_flatten] at he
    exact ⟨hx, he⟩
  · rintro ⟨hx, hy⟩
    refine ⟨_, ⟨hx, rfl⟩, ?_⟩
    rw [unflat_flatten]
    exact ⟨hdet _ hx, hy⟩

#print axioms MDef.cramer

/-- Lemma 2.46 (nri:s2:frame). Choose the positive solution of
the square equation and invert that root by Cramer's rule. -/
theorem MDef.inverse_root_original (hA : MDef 𝓢 W A) (hm : 0 < m) (ha : 0 < a)
    (hpos : ∀ u ∈ W, (A u).PosDef) : MDef 𝓢 W (fun u ↦ CFC.sqrt (A u)⁻¹) := by
  have hr := hA.sqrt hm ha (fun u hu ↦ (hpos u hu).posSemidef.nonneg)
  have hi := hr.cramer hm ha (fun u hu ↦ (root_positive (hpos u hu)).det_pos.ne')
  unfold MDef OMinimal.DefMap at hi ⊢
  simp only [Function.comp_apply] at hi ⊢
  rwa [Set.EqOn.image_eq (show EqOn
      (fun u ↦ concatenate u (flatten (CFC.sqrt (A u)⁻¹)))
      (fun u ↦ concatenate u (flatten (CFC.sqrt (A u))⁻¹)) W from
    fun u hu ↦ congrArg (fun X ↦ concatenate u (flatten X))
      (hpos u hu).posSemidef.inv_sqrt.symm)]

#print axioms MDef.inverse_root_original

variable {d r : ℕ}

/-- Lemma 2.46 (nri:s2:frame, eq:chart:project). Define the projected
vertical inclusion using the inverse of the pullback metric. -/
theorem projected_def_original {D : Point m → Matrix (Fin d) (Fin m) ℝ} {Z : Point m → Mat d}
    (V : Matrix (Fin d) (Fin r) ℝ) (hm : 0 < m) (hd : 0 < d) (hr : 0 < r)
    (hw : 𝓢.DefSet W) (hD : MDef 𝓢 W D) (hZ : MDef 𝓢 W Z)
    (hdet : ∀ u ∈ W, ((D u)ᵀ * Z u * D u).det ≠ 0) :
    MDef 𝓢 W (fun u ↦ projected (D u) (Z u) V) := by
  have hV := MDef.const hm hw V
  have hDZ := (hD.tr hm hd hm).mul hZ hm hm hd hd
  have hgi := (hDZ.mul hD hm hm hd hm).cramer hm hm hdet
  have hB := hgi.mul (hDZ.mul hV hm hm hd hr) hm hm hm hr
  exact hV.sub (hD.mul hB hm hd hm hr) hm hd hr

/-- Lemma 2.46 (nri:s2:frame, eq:chart:block). Normalize the projected
frame by the inverse square root of its Gram matrix. -/
theorem normalized_def_original {R : Point m → Matrix (Fin d) (Fin r) ℝ} {Z : Point m → Mat d}
    (hm : 0 < m) (hd : 0 < d) (hr : 0 < r)
    (hR : MDef 𝓢 W R) (hZ : MDef 𝓢 W Z)
    (hg : ∀ u ∈ W, ((R u)ᵀ * Z u * R u).PosDef) :
    MDef 𝓢 W (fun u ↦ normalized (R u) (Z u)) := by
  have hG := ((hR.tr hm hd hr).mul hZ hm hr hd hd).mul hR hm hr hd hr
  exact hR.mul (hG.inverse_root_original hm hr hg) hm hd hr hr

#print axioms projected_def_original
#print axioms normalized_def_original

end DefinableGradient.NormalChart.FrameCalc
