module

public import DefinableGradient.FiberDomainBase

/-! # Regular points in the first positive band of each fiber -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Unary
open Formula OMinimal Minimum Generic Cover
variable {S : OMinimal} {m : ℕ} {k : ℕ+} {U : Set (Point m)} {D : Set (Point (m + 1))}
    {f : Point (m + 1) → Point k}

/-- Lemma 2.53 (nri:s2:diff). Restrict to the smooth locus in the interior
of the domain. On a dense open base the exceptional fibers are finite, so
the first positive band stays in this smooth locus. -/
theorem regular_vertical_domain (ho : IsOpen U) (hu : S.DefSet U) (hD : S.DefSet D)
    (hf : S.DefMap D f)
    (hr : ∀ x ∈ U, ∃ η : ℝ, 0 < η ∧ ∀ s ∈ Ioo 0 η, concatenate x (singletonCoord s) ∈ D) :
    ∃ R ⊆ D, IsOpen R ∧ S.DefSet R ∧ ContDiffOn ℝ 1 f R ∧
      ∃ B, Good S U B ∧ ∃ g : Point m → ℝ, S.DefScalar univ g ∧ (∀ x, 0 < g x) ∧
        ∀ x ∈ B, ∀ s ∈ Ioo 0 (g x), concatenate x (singletonCoord s) ∈ R := by
  obtain ⟨R,hR,hreg⟩ := regular_base_map k.pos isOpen_interior (S.interior_def hD)
    (S.defMap_subset (Nat.succ_pos _) k.pos hf (S.interior_def hD) interior_subset)
  have hsmall : interior (D \ R) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hxi : x ∈ interior D := interior_mono sdiff_subset hx
    obtain ⟨y,hy,hyR⟩ := mem_closure_iff.mp (hR.dense hxi) _ isOpen_interior hx
    exact (interior_subset hy).2 hyR
  obtain ⟨E,hE,hEi,hfin⟩ := vertical_exceptional (S.difference hD hR.defSet) hsmall
  have hB : Good S U (interior (U \ E)) := by
    apply good_interior ho sdiff_subset (S.difference hu hE)
    intro V hV hv hn
    obtain ⟨y,hy,hyV⟩ := (interior_eq_empty_iff_dense_compl.mp hEi).exists_mem_open hv hn
    exact ⟨y,hyV,hV hyV,hy⟩
  obtain ⟨g,hg,hfront⟩ := first_positive_section hR.defSet
  refine ⟨R,hR.sub.trans interior_subset,hR.op,hR.defSet,hreg,_,hB,g,hg,fun x ↦ (hfront x).1,?_⟩
  intro x hx
  obtain ⟨η,hη,hseg⟩ := hr x (hB.sub hx)
  obtain ⟨δ,hδ,havoid⟩ := avoid_finite (hfin x (interior_subset hx).2) hη
  have hstrip : Ioo 0 δ ⊆ {s : ℝ | concatenate x (singletonCoord s) ∈ R} := by
    intro s hs
    exact Classical.byContradiction fun hn ↦ havoid s hs
      ⟨hseg s ⟨hs.1,hs.2.trans hδ.2⟩,hn⟩
  have hv : Continuous (fun s : ℝ ↦ concatenate x (singletonCoord s)) :=
    (splitHomeo m).continuous.comp (continuous_const.prodMk continuous_id)
  exact fun _ hs ↦ first_strip_inside (hR.op.preimage hv) (hfront x).1 (hfront x).2 hδ.1 hstrip hs

#print axioms regular_vertical_domain
end DefinableGradient.Unary
