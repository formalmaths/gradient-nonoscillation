module

public import DefinableGradient.CoverOpenBandsDomain
public import DefinableGradient.CoverDense

/-! # Finite decomposition of open definable sets up to closure -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Cover
open Formula Minimum OMinimal

/-- Lemma 2.37 (pre:cover), alternative open-set induction. Enumerate
vertical frontier points on a dense open base. For every pair of optional
endpoints take the interior of the locus where they give a valid interval.
Avoiding the finitely many frontiers of those loci suffices for density. -/
theorem open_bands {m : ℕ} {S : OMinimal} {U : Set (Point (m + 1))}
    (hm : 0 < m) (hd : S.DefSet U) (ho : IsOpen U) : DensePieces (OpenBand S U) U := by
  let B (x : Point m) := {t : ℝ | concatenate x (singletonCoord t) ∈ U}
  have hB : ScalarFamily S B :=
    ((first m 1).cat (coord (Fin.last m)).single).mem (Nat.succ_pos _) (Nat.succ_pos _) hd
  obtain ⟨V,N,f,hV,hf,hc,he⟩ := smooth_sheets hm hB.fiber_frontier hB.fiber_frontier_finite 1
  let F : Option (Fin N) → Point m → ℝ := fun i ↦ i.elim (fun _ ↦ 0) f
  have hF (i) : S.DefScalar univ (F i) := by
    cases i with
    | some i => exact hf i
    | none =>
      apply scalar_of_test
      exact (Test.true_test S _).conj ((second m 1 0).eq (Formula.const 0) S)
  have hC (i) : ContDiffOn ℝ 1 (F i) V := by
    cases i with
    | some i => change ContDiffOn ℝ 1 (f i) V; simpa using hc i
    | none => exact contDiffOn_const
  let I := Option (Fin N) × Option (Fin N)
  let D (p : I) := {x ∈ V | AdmissibleInterval U p.1.isSome p.2.isSome x (F p.1 x) (F p.2 x)}
  let W (p : I) := band (interior (D p)) p.1.isSome p.2.isSome (F p.1) (F p.2)
  have hD (p : I) : S.DefSet (D p) :=
    band_domain_def hm hd hV.defSet _ _ (hF p.1) (hF p.2)
  have hW (p : I) : W p ⊆ U ∧ OpenBand S U (W p) :=
    interior_band hm hd hV.defSet _ _ (hF p.1) (hF p.2) (hC p.1) (hC p.2)
  apply DensePieces.of_finite hW
  have hV' : Dense V := fun x ↦ hV.dense (mem_univ x)
  have hA := hV'.inter_of_isOpen_left (dense_interiors hD) hV.op
  intro z hz
  apply mem_closure_iff.mpr
  intro T hT hzT
  obtain ⟨x,⟨hx,hx'⟩,t,⟨htT,ht⟩,_⟩ := dense_values (hT.inter ho) hA
    (g := fun _ ↦ 0) continuousOn_const z ⟨hzT,hz⟩
  have hL : Continuous (fun t ↦ concatenate x (singletonCoord t)) :=
    (splitHomeo m).continuous.comp (continuous_const.prodMk continuous_id)
  have hop : IsOpen (B x) := ho.preimage hL
  obtain ⟨i,j,hi,hj,hs⟩ := endpoint_pair hop ht (hB.fiber_frontier_finite x)
    (fun i ↦ F i x) (he x hx)
  have hmem : x ∈ D (i,j) :=
    ⟨hx,fun a b ↦ (hi a).2.trans (hj b).2,
      fun a ↦ hL.frontier_preimage_subset U (hi a).1,
      fun b ↦ hL.frontier_preimage_subset U (hj b).1,hs⟩
  exact ⟨_,htT,mem_iUnion.mpr ⟨(i,j),x,hx' (i,j) hmem,t,
    fun a ↦ (hi a).2,fun b ↦ (hj b).2,rfl⟩⟩

#print axioms open_bands

end DefinableGradient.Cover
