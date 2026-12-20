module

public import DefinableGradient.AngularCostConclusion
public import DefinableGradient.AngularLimit
public import DefinableGradient.AngularDifferentiation
public import DefinableGradient.AngularRegularCost

/-! # Angular derivatives on negative levels -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Barrier
open Formula OMinimal

/-- Lemma 2.56 (nri:s2:angular). Select the bad unit directions and
differentiate their limit. The lower bound for its angular cost contradicts
Lemma 2.54 on any initial interval of good base parameters. -/
theorem angular_original : AngularStatement := by
  intro S k R A hR hA D hD G hc hg
  subst D
  let E := badRadii R A G
  let H := badParameters R E
  let U := interior H
  let Q := {z ∈ E | fstCoord 1 1 z ∈ U ∧ last 1 1 z 0 ∈ Ioo 0 R}
  obtain ⟨_,hH,hU,hdU,_,hdQ,hcl,v,hv,hY⟩ := bad_parameters_def (violations_def hA hc hg)
  obtain ⟨h,hh,hs⟩ := angular_limits hdU hdQ hv (fun z hz ↦ (hY z hz).2.2.1) hcl hR
  obtain ⟨V,hVU,_,hdV,O,hOQ,hO,_,hsmall,_,hvO,width,_,_,hreg⟩ :=
    angular_differentiation hR hU hdU hdQ (fun _ hz ↦ hz.2) hv hh
      (fun x hx ↦ by obtain ⟨b,hb,hi,_⟩ := (hs x hx).2; exact ⟨b,hb,hi⟩)
      (fun x hx ↦ by obtain ⟨_,_,_,hl⟩ := (hs x hx).2; exact hl)
  have hcost (x) (hx : x ∈ V) := angular_regular_cost hc hO hvO
    (fun z hz ↦ hY z (hOQ hz)) x (hreg x hx).1.1 (hreg x hx).2.1 (hreg x hx).2.2
  obtain ⟨κ,hκ,havoid⟩ := angular_cutoff hH hdV (angular_small_complement hsmall)
    (S.defMap_subset one_pos k.pos hh hdV hVU) (fun x hx ↦ (hs x (hVU hx)).1) hcost
  exact ⟨κ,hκ,fun a ha ↦ angular_radius hR hA ⟨ha.1,ha.2.trans_le hκ.2⟩ (havoid a ha)⟩

#print axioms angular_original
end DefinableGradient.Barrier
