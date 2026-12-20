module

public import DefinableGradient.QuadraticDifferentiate
public import DefinableGradient.InverseCoordinates

/-! # The two polynomial rescalings in the base derivative bound -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Barrier
open OMinimal Minimum Formula NormalChart
variable {S : OMinimal} {m : ℕ} {k : ℕ+} {F : Set (Point (m + 1))}

/-- Lemma 2.55 (nri:s2:quadratic). On the positive fiber, dividing a
definable vector by a nonzero polynomial scale preserves definability. -/
theorem divide_def {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {D : Set (Point n)}
    {u : Point n → Point d} (hu : S.DefMap D u) {a : Point n → ℝ}
    (ha : Term a) (hne : ∀ z ∈ D, a z ≠ 0) : S.DefMap D (fun z ↦ (a z)⁻¹ • u z) := by
  apply map_of_test
  have ht : Tuple (fun z : Point (n + d) ↦ a (fstCoord n d z) • last n d z) :=
    fun i ↦ (ha.lift d).mul (second n d i)
  apply iff_test (graph hu (Nat.add_pos_right n hd) hn (first n d) ht)
  intro z
  apply and_congr_right
  intro hz
  exact (eq_inv_smul_iff₀ (hne _ hz)).symm

/-- Lemma 2.55 (nri:s2:quadratic), definability of the selected value
g(b,s) = G(b,u(b,s)), using the graph of the selector over its exact domain. -/
theorem selected_value_def {D : Set (Point (m + k.val))} {G : Point (m + k.val) → ℝ}
    {u : Point (m + 1) → Point k} (hg : S.DefScalar D G) (hu : S.DefMap F u)
    (hmap : ∀ z ∈ F, concatenate (fstCoord m 1 z) (u z) ∈ D) :
    S.DefScalar F (fun z ↦ G (concatenate (fstCoord m 1 z) (u z))) := by
  apply scalar_of_test
  let n := m + 1
  have ht : Test S (fun z : Point (n + 1) ↦ ∃ y : Point k,
      (fstCoord n 1 z ∈ F ∧ y = u (fstCoord n 1 z)) ∧
      (concatenate (fstCoord m 1 (fstCoord n 1 z)) y ∈ D ∧
        last n 1 z 0 = G (concatenate (fstCoord m 1 (fstCoord n 1 z)) y))) := by
    apply exists_point (Nat.succ_pos _) k.pos
    exact (graph hu (Nat.add_pos_right _ k.pos) (Nat.succ_pos _) ((first n 1).lift k.val)
      (second _ _)).conj (scalar hg (Nat.add_pos_right _ k.pos) (Nat.add_pos_right _ k.pos)
        ((((first m 1).lift 1).lift k.val).cat (second _ _)) ((second n 1 0).lift k.val))
  apply iff_test ht
  intro z
  exact ⟨fun ⟨_,⟨hz,rfl⟩,_,h⟩ ↦ ⟨hz,h⟩,
    fun ⟨hz,h⟩ ↦ ⟨_,⟨hz,rfl⟩,hmap _ hz,h⟩⟩

/-- Lemma 2.55 (nri:s2:quadratic), base differentiation commutes with
multiplication by the inverse of the fixed vertical scale. -/
theorem base_norm_divide {n d : ℕ} (v : Point n → Point d) (a : ℝ) (ha : 0 ≤ a)
    (x : Point n) : ‖fderiv ℝ (fun y ↦ a⁻¹ • v y) x‖ = a⁻¹ * ‖fderiv ℝ v x‖ := by
  change ‖fderiv ℝ (a⁻¹ • v) x‖ = _
  rw [fderiv_const_smul_field,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha)]

/-- Lemma 2.55 (nri:s2:quadratic), regularity of the unscaled selector.
Recover u by multiplying the first rescaled selector by the height. -/
theorem unscaled_regular {O : Set (Point (m + 1))} {u : Point (m + 1) → Point k}
    (hr : ContDiffOn ℝ 1 (fun z ↦ (last m 1 z 0)⁻¹ • u z) O)
    (hp : ∀ z ∈ O, 0 < last m 1 z 0) : ContDiffOn ℝ 1 u O := by
  have hheight : ContDiff ℝ 1 (fun z : Point (m + 1) ↦ last m 1 z 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).contDiff.comp (unpack m 1).contDiff.snd
  exact (hheight.contDiffOn.smul hr).congr fun z hz ↦ (smul_inv_smul₀ (hp z hz).ne' (u z)).symm

#print axioms divide_def
#print axioms selected_value_def
#print axioms base_norm_divide
#print axioms unscaled_regular
end DefinableGradient.Barrier
