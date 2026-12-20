module

public import DefinableGradient.CoverDirectedDomains
public import DefinableGradient.CoverDirectedBand
public import DefinableGradient.CoverBaseOne
public import DefinableGradient.CoverDirectedWhitney

/-! # Dense decomposition of open definable sets by induction on dimension -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Cover

open OMinimal

/-- Lemma 2.37 (pre:cover). The direction is chosen in an arbitrary
nonempty open set. This lets us retain the transverse estimates on the
two endpoint graphs while arranging transversality on the sides. -/
theorem directed_cover (S : OMinimal) (n : ℕ) (hn : 1 ≤ n) :
    ∀ U Ω : Set (Point n), S.DefSet U → IsOpen U → IsOpen Ω → Ω.Nonempty →
    DensePieces (fun W ↦ S.DefSet W ∧ IsOpen W ∧ ∃ v ∈ Ω, Directed S W v) U := by
  induction n,hn using Nat.le_induction with
  | base =>
    intro U Ω hd ho hop hne
    refine ⟨{U},finite_singleton _,?_,?_⟩
    · rintro _ (rfl : _ = U)
      exact ⟨Subset.rfl,hd,ho,directed_one hd hop hne⟩
    · rw [sUnion_singleton]
      exact subset_closure
  | succ m hm ih =>
    intro U Ω hd ho hop hne
    refine (open_bands hm hd ho).bind ?_
    rintro W _ ⟨D,a,b,f,g,hD,hdo,hf,hg,hc,he,_,_,_,rfl⟩
    have hdomains := directed_domains hm hD hdo hf hg hc he hop hne
    let Q := fun W : Set (Point m) ↦ S.DefSet W ∧ IsOpen W ∧ ∃ v ∈ Ω,
      Directed S (band W a b f g) v
    have hpieces : DensePieces Q D := by
      refine hdomains.bind ?_
      rintro W hw ⟨hdW,hoW,V,K,hopV,hneV,hΩ,hK,ht⟩
      let T := (splitHomeo m) ⁻¹' V
      have hot : IsOpen T := hopV.preimage (splitHomeo m).continuous
      have hnt : T.Nonempty := hneV.preimage (splitHomeo m).surjective
      refine (ih W (Prod.fst '' T) hdW hoW (isOpenMap_fst _ hot) (hnt.image _)).bind ?_
      rintro B hb ⟨hdB,hoB,u,⟨⟨w,t⟩,hwt,rfl⟩,hu⟩
      have hv : concatenate w (singletonCoord t) ∈ V := hwt
      have hdir : Directed S (band B a b f g) (concatenate w (singletonCoord t)) := by
        refine directed_band hm hdB hoB hf hg (hc.continuousOn.mono (hb.trans hw))
          (he.continuousOn.mono (hb.trans hw)) hu hK ?_
        intro x hx
        obtain ⟨h₁,h₂⟩ := ht _ hv x (hb hx)
        exact ⟨h₁.filter_mono (nhdsWithin_mono _ (image_mono hb)),
          h₂.filter_mono (nhdsWithin_mono _ (image_mono hb))⟩
      refine ⟨{B},finite_singleton _,?_,?_⟩
      · rintro _ (rfl : _ = B)
        exact ⟨Subset.rfl,hdB,hoB,_,hΩ hv,hdir⟩
      · rw [sUnion_singleton]
        exact subset_closure
    refine lift_band hpieces hc.continuousOn he.continuousOn ?_
    rintro B hb ⟨hdB,hoB,hdir⟩
    exact ⟨band_def hm hdB a b hf hg,band_open hoB a b (hc.continuousOn.mono hb)
      (he.continuousOn.mono hb),hdir⟩

/-- Lemma 2.37 (pre:cover). A second induction uses the transverse
direction as the vertical axis. The resulting pieces control every scalar
function satisfying a uniform local Lipschitz bound. -/
theorem open_whitney (S : OMinimal) (n : ℕ) (hn : 1 ≤ n) :
    ∀ U : Set (Point n), S.DefSet U → IsOpen U →
    DensePieces (fun W ↦ S.DefSet W ∧ Whitney W) U := by
  induction n,hn using Nat.le_induction with
  | base => exact fun _ hd _ ↦ whitney_one hd
  | succ m hm ih =>
    intro U hd ho
    refine (directed_cover S _ hm.step U univ hd ho isOpen_univ univ_nonempty).bind ?_
    rintro W _ ⟨hdW,hoW,v,_,hv⟩
    exact directed_whitney hm hdW hoW hv ih

#print axioms directed_cover
#print axioms open_whitney

end DefinableGradient.Cover
