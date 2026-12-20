module

public import DefinableGradient.JetEnergy
public import DefinableGradient.JetResidual

/-! # Definability of the full residual derivative -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ProfileJet
open Matrix OMinimal Formula Minimum WithLp

variable (C : Disk)

/-- Lemma 3.15 (lem:disk-jet), dimension of the five parameter blocks. -/
abbrev size (C : Disk) := (C.m + (1 + (C.m + (C.k.val + C.m))))

/-- Lemma 3.15 (lem:disk-jet), the encoded domain of the jet. -/
abbrev domain := (coordinates C.m C.k.val) ⁻¹' C.𝓥

/-- Lemma 3.15 (lem:disk-jet), matrix of the derivative with the
columns in the order y, λ, p, z, u. -/
def differential := jacobian (C.𝓡 ∘ coordinates C.m C.k.val)

/-- Lemma 3.15(i) (lem:disk-jet), definability of the residual
Jacobian on the open domain by definability of derivatives. -/
theorem differential_def :
    C.S.DefMap (domain C) (flatten ∘ differential C) := by
  have ho := (open_parameters C).preimage (coordinates C.m C.k.val).continuous
  refine RankAux.jacobian_def C.positiveDim ho ?_ ?_
  · apply map_of_test
    obtain ⟨hy,hr,hp,hz,hu⟩ := blocks (m := C.m) (k := C.k.val) (first (size C) C.m)
    exact residual_test C (Nat.add_pos_right _ C.positiveDim) hy hr hp hz hu (second _ C.m)
  · exact ((regular C).1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp
      (coordinates C.m C.k.val).contDiff.contDiffOn (fun _ hx ↦ hx)

/-- Lemma 3.15(i) (lem:disk-jet), matrix application recovers the
full derivative on arbitrary parameter directions. -/
theorem differential_apply {x} (hx : x ∈ domain C) (v : Jet C.m C.k) :
    toEuclideanLin (differential C x) (jetVector v) = fderiv ℝ C.𝓡 (decode x) v := by
  let L := coordinates C.m C.k.val
  have h : L x ∈ C.𝓥 := hx
  have hd := ((regular C).1.contDiffAt ((open_parameters C).mem_nhds h)).differentiableAt
    (by norm_num)
  have he := hd.hasFDerivAt.comp x L.hasFDerivAt
  rw [differential,jacobian,LinearEquiv.apply_symm_apply]
  exact (DFunLike.congr_fun he.fderiv (jetVector v)).trans
    (congrArg (fderiv ℝ C.𝓡 (decode x)) (decode_jet v))

#print axioms size
#print axioms domain
#print axioms differential
#print axioms differential_def
#print axioms differential_apply

end DefinableGradient.NormalChart.ProfileJet
