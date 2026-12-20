module

public import DefinableGradient.CoverSeparated
public import DefinableGradient.CoverBands
public import DefinableGradient.CoverBandSegment
public import DefinableGradient.ArcDef

/-! # The one-dimensional bases for the induction on open sets -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Cover

/-- Lemma 2.37 (pre:cover). The frontier on a line consists of finitely
many points. At each singleton, every nonzero direction works. -/
theorem directed_one {S : OMinimal} {U Ω : Set (Point 1)} (hd : S.DefSet U)
    (ho : IsOpen Ω) (hn : Ω.Nonempty) : ∃ v ∈ Ω, Directed S U v := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨v,hv,hv'⟩ := (infinite_of_mem_nhds x (ho.mem_nhds hx)).exists_notMem_finite
    (finite_singleton (0 : Point 1))
  have hne : v ≠ 0 := hv'
  let A := fun t ↦ singletonCoord '' ({t} : Set ℝ)
  refine ⟨v,hv,hne,A '' (singletonCoord ⁻¹' frontier U), (line_frontier hd).image _,?_,?_⟩
  · intro z hz
    have he : singletonCoord (z 0) = z := by
      ext i
      rw [Fin.fin_one_eq_zero i]
      rfl
    have h : z 0 ∈ singletonCoord ⁻¹' frontier U := he.symm ▸ hz
    exact ⟨_, mem_image_of_mem A h, z 0, mem_singleton _, he⟩
  · rintro _ ⟨t,_,rfl⟩
    refine ⟨Arc.real_range S (convex_singleton _), ‖v‖⁻¹,
      inv_pos.mpr (norm_pos_iff.mpr hne), ?_⟩
    intro z hz
    have hA : A t = {singletonCoord t} := image_singleton
    rw [hA] at hz ⊢
    subst z
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [mem_singleton_iff] at hw
    subst w
    intro s
    rw [sub_self, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
      mul_left_comm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne), mul_one]

/-- Lemma 2.37 (pre:cover). Every definable subset of a line is a finite
union of definable convex pieces. No openness assumption is needed. -/
theorem whitney_one {S : OMinimal} {U : Set (Point 1)} (hd : S.DefSet U) :
    DensePieces (fun W ↦ S.DefSet W ∧ Whitney W) U := by
  obtain ⟨T,hT,hc,heq⟩ := S.line ((S.defSet_pos one_pos _).mp hd)
  refine ⟨(fun I ↦ singletonCoord '' I) '' T, hT.image _, ?_, ?_⟩
  · rintro _ ⟨I,hi,rfl⟩
    refine ⟨?_,Arc.real_range S (hc I hi),whitney_convex ?_⟩
    · rintro _ ⟨t,ht,rfl⟩
      exact (show t ∈ singletonCoord ⁻¹' U by rw [← heq]; exact ⟨I,hi,ht⟩)
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
      exact ⟨_,hc I hi hx hy ha hb hab,rfl⟩
  · intro z hz
    have he : singletonCoord (z 0) = z := by
      ext i
      rw [Fin.fin_one_eq_zero i]
      rfl
    have h : z 0 ∈ ⋃₀ T := by
      rw [heq,mem_preimage,he]
      exact hz
    obtain ⟨I,hi,ht⟩ := h
    exact subset_closure ⟨_,mem_image_of_mem _ hi, z 0, ht,he⟩

#print axioms directed_one
#print axioms whitney_one
end DefinableGradient.Cover
