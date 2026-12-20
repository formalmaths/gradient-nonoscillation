module

public import DefinableGradient.FrameSqrt
public import DefinableGradient.InverseCoordinates

/-! # The projected vertical inclusion of Lemma 2.46 -/

@[expose] public section
noncomputable section
open Set WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder
namespace DefinableGradient.NormalChart
open Formula Minimum OMinimal

variable {𝓢 : OMinimal} {m : ℕ} {k : ℕ+} {L ε : ℝ} {β : ℚ}
    {𝔹 : Set (Point (m + k.val))} {M : Point (m + k.val) → Mat (m + k.val)}
    {J : Set ℝ} {𝓓 : Set (Set ℝ)} {b : ℝ → Point m} {h : Point m → Point k}
    {P : Point m → Point (m + k.val)} {𝓤 : Set (Point m)}
    {M₀ : Point m → Mat (m + k.val)} {E : Matrix (Fin (m + k.val)) (Fin k) ℝ}

/-- Lemma 2.46 (eq:chart:project), tangent vectors of the graph in the
original block coordinates. -/
theorem FrameData.tangent (f : FrameData 𝓢 m k L ε β 𝔹 M J 𝓓 b h P 𝓤 M₀ E)
    {W : Set (Point m)} (ho : IsOpen W) (hp : ContDiffOn ℝ 1 P W) (hh : ContDiffOn ℝ 1 h W)
    (u) (hu : u ∈ W) (v : Point m) :
    toEuclideanLin (jacobian P u) v = concatenate v (toEuclideanLin (jacobian h u) v) := by
  have hdP := ((hp.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds hu)).hasFDerivAt
  have hdh := ((hh.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds hu)).hasFDerivAt
  have hd := (unpack m k.val).hasFDerivAt.comp u hdP
  have hpair := (hasFDerivAt_id u).prodMk hdh
  have he := hd.congr_of_eventuallyEq (f₁ := fun x ↦ (x, h x)) (by
    filter_upwards with x
    simp only [Function.comp_apply, f.graph x, unpack_cat])
  apply (unpack m k.val).injective
  rw [unpack_cat, jacobian, jacobian, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact DFunLike.congr_fun (he.unique hpair) v

/-- Lemma 2.46 (eq:chart:project), a tangent vector determines its
horizontal component, and a vertical tangent vector vanishes. -/
theorem FrameData.graph_direct (f : FrameData 𝓢 m k L ε β 𝔹 M J 𝓓 b h P 𝓤 M₀ E)
    {W : Set (Point m)} (ho : IsOpen W) (hp : ContDiffOn ℝ 1 P W) (hh : ContDiffOn ℝ 1 h W)
    (u) (hu : u ∈ W) :
    Function.Injective (jacobian P u).mulVec ∧
    ∀ v w, E *ᵥ v = jacobian P u *ᵥ w → v = 0 := by
  constructor
  · intro x y he
    have he' : toEuclideanLin (jacobian P u) (toLp 2 x) =
        toEuclideanLin (jacobian P u) (toLp 2 y) := congrArg (toLp 2) he
    have hfst := congrArg (unpack m k.val) he'
    rw [f.tangent ho hp hh u hu, f.tangent ho hp hh u hu, unpack_cat, unpack_cat] at hfst
    exact WithLp.toLp_injective 2 (congrArg Prod.fst hfst)
  · intro v w he
    have he' : toEuclideanLin E (toLp 2 v) =
        toEuclideanLin (jacobian P u) (toLp 2 w) := congrArg (toLp 2) he
    have he'' := congrArg (unpack m k.val) he'
    rw [f.vertical, f.tangent ho hp hh u hu, unpack_cat, unpack_cat, Prod.mk.injEq] at he''
    have hv := he''.2
    rw [← he''.1, map_zero] at hv
    exact congrArg WithLp.ofLp hv

#print axioms FrameData.tangent
#print axioms FrameData.graph_direct

namespace FrameCalc
variable {d r : ℕ} (D : Matrix (Fin d) (Fin m) ℝ) (Z : Mat d) (V : Matrix (Fin d) (Fin r) ℝ)

/-- Lemma 2.46 (eq:chart:project), project the vertical inclusion V
off the tangent columns using the metric Z. -/
def projected : Matrix (Fin d) (Fin r) ℝ :=
  V - D * ((Dᵀ * Z * D)⁻¹ * (Dᵀ * Z * V))

/-- Lemma 2.46 (eq:chart:project), positivity of the metric on an
injectively represented subspace. -/
theorem gram_pos (hz : Z.PosDef) (hd : Function.Injective D.mulVec) :
    (Dᵀ * Z * D).PosDef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hz.conjTranspose_mul_mul_same hd

/-- Lemma 2.46 (eq:chart:project), orthogonality of the projected columns. -/
theorem projected_orthogonal (h : (Dᵀ * Z * D).det ≠ 0) :
    Dᵀ * Z * projected D Z V = 0 := by
  rw [projected, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mul, sub_self]

/-- Lemma 2.46 (eq:chart:project), the projection is injective because
the original vertical directions have trivial intersection with the tangent. -/
theorem projected_injective (hd : ∀ v w, V *ᵥ v = D *ᵥ w → v = 0) :
    Function.Injective (projected D Z V).mulVec := by
  intro v w hv
  have he : projected D Z V *ᵥ (v - w) = 0 := by
    rw [Matrix.mulVec_sub, hv, sub_self]
  rw [projected, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, sub_eq_zero] at he
  exact sub_eq_zero.mp (hd _ _ he)

/-- Lemma 2.46 (eq:chart:project), positive definite Gram matrix on
the projected vertical directions. -/
theorem projected_gram (hz : Z.PosDef) (hd : ∀ v w, V *ᵥ v = D *ᵥ w → v = 0) :
    ((projected D Z V)ᵀ * Z * projected D Z V).PosDef :=
  gram_pos _ _ hz (projected_injective D Z V hd)

#print axioms projected
#print axioms gram_pos
#print axioms projected_orthogonal
#print axioms projected_injective
#print axioms projected_gram

end FrameCalc

end DefinableGradient.NormalChart
