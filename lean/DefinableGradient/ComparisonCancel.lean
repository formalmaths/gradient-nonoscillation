module

public import DefinableGradient.ComparisonSpectral

/-! # Cancellation in the ordinary derivative of the lifted matrix -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Comparison
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace Sample
variable (C : DataLift) {b c w : Point C.m} {y z v : Point (C.m + 1)}
    {G : Set (Point C.m)} {Λ : ℝ}
    {E : Point C.m → Mat (C.m + 1)} {L : Point (C.m + 1) → Mat (C.m + 1)}
    {j : Fin (C.m + 1)}

/-- Lemma 4.12 (nri:rows, eq:lift-cancel). Linear part in y of P(y)v. -/
def linearPart {m : ℕ} (v : Point (m + 1)) : Point (m + 1) →L[ℝ] Point (m + 1) :=
  height.smulRight (horizontal (base v)) - Lift.last v • horizontal.comp foot

/-- Lemma 4.12 (nri:rows, eq:lift-cancel). The last component λ is constant in y. -/
theorem affine (hy : y ∈ cylinder C.U (Ioi 0)) (v : Point (C.m + 1)) :
    toEuclideanLin (C.proj y) v =
      linearPart v y + Lift.last v • pair (0 : Point C.m) 1 := by
  have h := projected C hy v
  apply (splitHomeo C.m).symm.injective
  apply Prod.ext
  · change base (toEuclideanLin (C.proj y) v) = foot _
    have hb (x : Point C.m) : foot (horizontal x) = x := (Annulus.projections x 0).1
    have h₀ : foot (pair (0 : Point C.m) 1) = 0 := (Annulus.projections _ _).1
    change _ = foot (Lift.last y • horizontal (base v) - Lift.last v • horizontal (base y)
      + Lift.last v • pair (0 : Point C.m) 1)
    rw [h.1,map_add,map_sub,map_smul,map_smul,map_smul,hb,hb,h₀,smul_zero,add_zero]
  · have hb (x : Point C.m) : height (horizontal x) = 0 := (Annulus.projections x 0).2
    have h₁ : height (pair (0 : Point C.m) 1) = 1 := (Annulus.projections _ _).2
    change Lift.last (toEuclideanLin (C.proj y) v) = height
      (Lift.last y • horizontal (base v) - Lift.last v • horizontal (base y)
        + Lift.last v • pair (0 : Point C.m) 1)
    rw [h.2,map_add,map_sub,map_smul,map_smul,map_smul,hb,hb,h₁,smul_zero,smul_zero,
      sub_zero,zero_add,smul_eq_mul,mul_one]

/-- Lemma 4.12 (nri:rows, eq:lift-cancel). The elementary cancellation
before applying E. -/
theorem affine_cancel (hy : y ∈ cylinder C.U (Ioi 0)) (v z : Point (C.m + 1)) :
    Lift.last y • linearPart v z + Lift.last v • toEuclideanLin (C.proj y) z =
      Lift.last z • toEuclideanLin (C.proj y) v := by
  rw [affine C hy,affine C hy]
  have he (a b : Point (C.m + 1)) : linearPart a b =
      Lift.last b • horizontal (base a) - Lift.last a • horizontal (base b) := rfl
  rw [he,he,he]
  module

/-- Lemma 4.12 (nri:rows, eq:lift-cancel). Differentiate L(·)v by the
product rule in the direction z, then insert E⁻¹E. -/
theorem cancellation (hG : G ∈ C.family) (ho : IsOpen G)
    (hc : ContDiffOn ℝ 1 E G) (hdet : ∀ x ∈ G, 0 < (E x).det)
    (hL : ∀ x ∈ cylinder G (Ioi 0), L x = E (base x) * C.proj x)
    (hy : y ∈ C.annulus) (hb : base y ∈ G) (v z : Point (C.m + 1)) :
    DifferentiableAt ℝ (fun x ↦ toEuclideanLin (L x) v) y ∧
    Lift.last y • fderiv ℝ (fun x ↦ toEuclideanLin (L x) v) y z +
      Lift.last v • toEuclideanLin (L y) z =
        Lift.last y • toEuclideanLin (fderiv ℝ E (base y) (base z) * (E (base y))⁻¹)
          (toEuclideanLin (L y) v) + Lift.last z • toEuclideanLin (L y) v := by
  have hu := (annular C hy).2.1
  have hs : 0 < Lift.last y := hu.2
  have hn : ∀ᶠ x in 𝓝 y, x ∈ cylinder G (Ioi 0) :=
    (foot.continuous.continuousAt.eventually (ho.eventually_mem hb)).and
      (height.continuous.continuousAt.eventually (isOpen_Ioi.eventually_mem hs))
  have hp : HasFDerivAt (fun x ↦ toEuclideanLin (C.proj x) v) (linearPart v) y := by
    refine ((linearPart v).hasFDerivAt.add_const
      (Lift.last v • pair (0 : Point C.m) 1)).congr_of_eventuallyEq ?_
    exact hn.mono fun x hx ↦ affine C ⟨hG.1 hx.1,hx.2⟩ v
  have he := ((hc.contDiffAt (ho.mem_nhds hb)).differentiableAt one_ne_zero).hasFDerivAt
  have hd := (chartAction.hasFDerivAt.comp y (he.comp y foot.hasFDerivAt)).clm_apply hp
  have hl (x) (hx : x ∈ cylinder G (Ioi 0)) (u) : toEuclideanLin (L x) u =
      toEuclideanLin (E (base x)) (toEuclideanLin (C.proj x) u) := by
    rw [hL _ hx,Rotation.act_mul]
  have hd' := hd.congr_of_eventuallyEq (f₁ := fun x ↦ toEuclideanLin (L x) v)
    (hn.mono fun x hx ↦ hl x hx v)
  have hder : fderiv ℝ (fun x ↦ toEuclideanLin (L x) v) y z =
      toEuclideanLin (E (base y)) (linearPart v z) +
        toEuclideanLin (fderiv ℝ E (base y) (base z)) (toEuclideanLin (C.proj y) v) :=
    DFunLike.congr_fun hd'.fderiv z
  have hdE := isUnit_iff_ne_zero.mpr (hdet _ hb).ne'
  have hh : y ∈ cylinder G (Ioi 0) := ⟨hb,hs⟩
  refine ⟨hd'.differentiableAt,?_⟩
  rw [hder,hl _ hh,hl _ hh,Rotation.act_mul,← Rotation.act_mul (E (base y))⁻¹,
    nonsing_inv_mul _ hdE,Rotation.act_one,smul_add]
  have heq := congrArg (toEuclideanLin (E (base y))) (affine_cancel C hu v z)
  rw [map_add,map_smul,map_smul,map_smul] at heq
  rw [← heq]
  abel

#print axioms linearPart
#print axioms affine
#print axioms affine_cancel
#print axioms cancellation

end DefinableGradient.Lift.Comparison
