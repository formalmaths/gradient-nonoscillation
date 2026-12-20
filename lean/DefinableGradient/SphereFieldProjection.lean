module

public import DefinableGradient.SphereFieldVertical
public import DefinableGradient.FreezeOriginal

/-! # The point base and the projection at a positive multiple -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Comparison
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data) (L : Field C)
  {n : ℕ} {u : Point n → Point (C.m + 1)} {z : Point n → Point C.k}
  {p : Point (C.m + 1) × Point C.k}

open InnerProductSpace
variable {m k : ℕ}

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-shape). In dimension
zero the limit of the base position is its only value. -/
theorem point_position : ∀ b ∈ C.U, C.m = 0 → C.P b = 0 := by
  intro b _ hm
  have : Subsingleton (Point C.m) := by rw [hm]; infer_instance
  by_contra hn
  have h := C.limit _ (norm_pos_iff.mpr hn)
  obtain ⟨t,_,ht⟩ := ne_empty_iff_nonempty.mp (fun he ↦ C.time.proper (he ▸ h))
  rw [Function.comp_apply,sub_zero,Subsingleton.elim (C.B t) b] at ht
  exact lt_irrefl _ ht

/-- Lemma 4.7 (lem:sphere-field, eq:sphere-shape). At the
nonzero normal sz the projection of Lemma 3.11 acts as Π(z). -/
theorem at_scaled {z v : Point k} {s : ℝ} (hz : ‖z‖ = 1) (hs : 0 < s) :
    toEuclideanLin (1 - ‖s • z‖ ^ (-2 : ℝ) •
      vecMulVec (s • z).ofLp (s • z).ofLp) v = project z v := by
  let w := s • z
  have hd : dotProduct w.ofLp v.ofLp = ⟪w,v⟫ := by
    rw [PiLp.inner_apply]
    simp only [dotProduct,Real.inner_apply]
  have hact : toEuclideanLin (vecMulVec w.ofLp w.ofLp) v = ⟪w,v⟫ • w := by
    apply PiLp.ext
    intro i
    change (vecMulVec w.ofLp w.ofLp *ᵥ v.ofLp) i = _
    rw [vecMulVec_mulVec,hd]
    exact mul_comm _ _
  have he : ‖s • z‖ = s := by rw [norm_smul,hz,mul_one,Real.norm_of_nonneg hs.le]
  rw [he,Real.rpow_neg hs.le,Real.rpow_two,map_sub,LinearMap.sub_apply,
    Rotation.act_one,map_smul,LinearMap.smul_apply]
  change v - (s ^ 2)⁻¹ • toEuclideanLin (vecMulVec w.ofLp w.ofLp) v = _
  rw [hact,project]
  unfold w
  rw [real_inner_smul_left,smul_smul,smul_smul,
    show (s^2)⁻¹ * (s * ⟪z,v⟫) * s = ⟪z,v⟫ by field_simp]

/-- Lemma 4.7 (lem:sphere-field). The small parameter of the
angular comparison. -/
def alpha (y : Point (C.m + 1)) :=
  y (Fin.last C.m) * (‖y‖ ^ ((C.β : ℝ)-1) + ‖fderiv ℝ C.N (fstCoord C.m 1 y)‖)

#print axioms point_position
#print axioms at_scaled
#print axioms alpha

end DefinableGradient.Polar.Comparison
