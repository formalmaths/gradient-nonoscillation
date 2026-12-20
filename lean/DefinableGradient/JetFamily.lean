module

public import DefinableGradient.JetPlacement

/-! # Definability of the two sets and profile differential -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.NormalChart.ProfileJet
open Matrix OMinimal Formula Minimum WithLp

variable (C : Disk)

/-- Lemma 3.15(i) (lem:disk-jet), test the intersection 𝓔 in Euclidean
jet coordinates. -/
theorem valid_test : Test C.S (fun x : Point (size C) ↦ decode x ∈ valid C) := by
  have h : Test C.S (fun x ↦ x ∈ profileDomain C) := profile_domain_def C
  apply iff_test ((parameter_test C).conj h)
  exact fun _ ↦ ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,h.1.1,h.2⟩⟩

/-- Lemma 3.15(i) (lem:disk-jet, it:disk:family), the two definable
sets with the exact parameter order. -/
theorem family_def :
    C.S.DefSet (jetVector '' parameters C) ∧ C.S.DefSet (jetVector '' valid C) :=
  ⟨image_def C (parameter_test C),image_def C (valid_test C)⟩

/-- Lemma 3.15(ii) (lem:disk-jet), f and its Euclidean gradient on
the open parameter preimage of Ω. -/
theorem profile_def :
    C.S.DefScalar (profileDomain C) (profile C ∘ coordinates C.m C.k.val) ∧
    C.S.DefMap (profileDomain C) (gradient (profile C ∘ coordinates C.m C.k.val)) := by
  let L := coordinates C.m C.k.val
  have hn : 0 < size C := Nat.add_pos_left C.positiveDim _
  have hd := (dim C.m C.k).pos
  have hy : C.S.DefMap (domain C) (placement C ∘ L) := by
    apply map_of_test
    exact placement_test C (Nat.add_pos_left hn _) (first _ _) (second _ _)
  have hy' := C.S.defMap_subset hn hd hy (profile_domain_def C) (fun _ hx ↦ hx.1)
  have hf : C.S.DefScalar (profileDomain C) (profile C ∘ L) :=
    RankAux.compose_def hd hy' (F := singletonCoord ∘ C.F) C.flow.definableF (fun _ hx ↦ hx.2)
  have h := regular_profile C
  exact ⟨hf,gradient_def C.S (n := ⟨size C,hn⟩) (h.1.preimage L.continuous)
    (h.2.comp L.contDiff.contDiffOn (fun _ hx ↦ hx)) hf⟩

/-- Lemma 3.15(ii) (lem:disk-jet), evaluate Df on the jet direction
using the Euclidean gradient in the specified block order. -/
theorem profile_apply {x} (hx : x ∈ profileDomain C) (v : Jet C.m C.k) :
    ⟪gradient (profile C ∘ coordinates C.m C.k.val) x, jetVector v⟫ =
      fderiv ℝ (profile C) (decode x) v := by
  let L := coordinates C.m C.k.val
  have h := regular_profile C
  have hd := (h.2.contDiffAt (h.1.mem_nhds hx)).differentiableAt one_ne_zero
  have he := hd.hasFDerivAt.comp x L.hasFDerivAt
  rw [inner_gradient_left]
  exact (DFunLike.congr_fun he.fderiv (jetVector v)).trans
    (congrArg (fderiv ℝ (profile C) (decode x)) (decode_jet v))

#print axioms valid_test
#print axioms family_def
#print axioms profile_def
#print axioms profile_apply

end DefinableGradient.NormalChart.ProfileJet
