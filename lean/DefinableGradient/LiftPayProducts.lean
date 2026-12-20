module

public import DefinableGradient.LiftPayExtract

/-! # Differentiating the two displacement identities -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Lift.Sample
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp InnerProductSpace
variable (C : DataLift) {b c : Point C.m} {y z v : Point (C.m + 1)}
    {Y : Mat (C.m + 1)} {i : Fin C.q}
    {U S : Set (Point C.m)}
    {E : Point C.m → Mat (C.m + 1)} {l : Fin C.m} {i' j : Fin (C.m + 1)}
    {π : Fin (C.m + 1) → Fin C.q} {υ : Fin (C.m + 1) → Point C.m → Point (C.m + 1)}
    {w : Point C.m → Point (C.m + 1)}
open Bands
open Rows

/-- Lemma 4.11 (nri:pk:lift, eq:lift-compact). Base derivative in the split coordinates. -/
def foot {m : ℕ} : Point (m + 1) →L[ℝ] Point m :=
  (ContinuousLinearMap.fst ℝ _ _).comp (unpack m 1).toContinuousLinearMap

/-- Lemma 4.11 (nri:pk:lift, eq:lift-compact). Last-coordinate derivative. -/
def height {m : ℕ} : Point (m + 1) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last m)

/-- Lemma 4.11 (nri:pk:lift, eq:lift-compact). The two products recover τ and υ−ι. -/
theorem products (w : Point C.m → Point (C.m + 1)) (hy : y ∈ cylinder C.U (Ioi 0)) :
    0 < C.u y ∧ C.u y • theta C w y = tau C w (base y) ∧
    Lift.last y • theta C w y = w (base y) - horizontal (base y) := by
  have ha := C.width.2.1 _ hy.1
  have hs : 0 < Lift.last y := hy.2
  have hu := C.ratio y hy
  have hp : 0 < C.u y := hu.symm ▸ mul_pos (inv_pos.mpr ha) hs
  refine ⟨hp,smul_inv_smul₀ hp.ne' _,?_⟩
  unfold theta tau displacement
  rw [hu,← mul_smul,← mul_smul,show Lift.last y * ((C.a (base y))⁻¹ *
    Lift.last y)⁻¹ * (C.a (base y))⁻¹ = 1 by field_simp,one_smul]

/-- Lemma 4.11 (nri:pk:lift, eq:lift-controlled). Differentiate uθ=τ and
sθ=υ−ι in an open neighbourhood of the annular point. -/
theorem product_derivatives (ho : y ∈ C.O) (hw : DifferentiableAt ℝ w (base y))
    (ht : DifferentiableAt ℝ (tau C w) (base y)) (v : Point (C.m + 1)) :
    C.u y • fderiv ℝ (theta C w) y v + fderiv ℝ C.u y v • theta C w y =
      fderiv ℝ (tau C w) (base y) (base v) ∧
    Lift.last y • fderiv ℝ (theta C w) y v + Lift.last v • theta C w y =
      fderiv ℝ w (base y) (base v) - horizontal (base v) := by
  have hy := C.obsDomain.1 ho
  have hn : ∀ᶠ x in 𝓝 y, x ∈ cylinder C.U (Ioi 0) :=
    Filter.mem_of_superset (C.obsDomain.2.2.1.mem_nhds ho) C.obsDomain.1
  have hb : HasFDerivAt base foot y := foot.hasFDerivAt
  have hr : HasFDerivAt Lift.last height y := height.hasFDerivAt
  have ha := (C.width.1.contDiffAt (C.base.1.mem_nhds hy.1)).differentiableAt (by norm_num)
  have hu : DifferentiableAt ℝ C.u y := by
    have h := ((ha.comp y hb.differentiableAt).inv (C.width.2.1 _ hy.1).ne').mul
      hr.differentiableAt
    exact h.congr_of_eventuallyEq (hn.mono fun x hx ↦ C.ratio x hx)
  have hτ := ht.hasFDerivAt.comp y hb
  have hθ : DifferentiableAt ℝ (theta C w) y :=
    (hu.inv (products C w hy).1.ne').smul hτ.differentiableAt
  have h₁ := (hu.hasFDerivAt.smul hθ.hasFDerivAt).unique
    (hτ.congr_of_eventuallyEq (hn.mono fun _ hx ↦ (products C w hx).2.1))
  have h₂ := (hr.smul hθ.hasFDerivAt).unique
    (((hw.hasFDerivAt.comp y hb).sub (horizontal.hasFDerivAt.comp y hb)).congr_of_eventuallyEq
      (hn.mono fun _ hx ↦ (products C w hx).2.2))
  exact ⟨DFunLike.congr_fun h₁ v,DFunLike.congr_fun h₂ v⟩

#print axioms foot
#print axioms height
#print axioms products
#print axioms product_derivatives

end DefinableGradient.Lift.Sample
