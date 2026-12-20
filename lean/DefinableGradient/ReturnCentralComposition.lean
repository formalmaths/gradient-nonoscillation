module

public import DefinableGradient.ReturnCentralGroup
public import DefinableGradient.ReturnCentralRadial

/-! # The radial composition on its precise domain -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return.Central
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

open WithLp
variable (C : Anchored) {E : Set (Point C.m)}
  {O : Set (Point C.m × ℝ)} {ρ : ℝ}
  {F H : (Point C.m × ℝ) × ℝ → ℝ}
local notation "P₀" => (Set.inter (Set.prod E C.I) (Set.preimage C.ζ O))
local notation "T₀" => (Ioo (0 : ℝ) ρ)

/-- Lemma 6.4 (nri:central, eq:central-domain).
Pull back the open set O and compose F with the radial map there.
At each fixed pair, the label derivative is unchanged. -/
theorem height_regular (ho : IsOpen E) (hw : E ⊆ C.W) (hu : IsOpen O)
    (hf : ContDiffOn ℝ 2 F (O ×ˢ T₀))
    (hp : ∀ w ∈ O, ∀ s ∈ T₀, 0 < deriv (fun t ↦ F (w, t)) s)
    (hh : ∀ p ∈ P₀, ∀ s ∈ T₀, H (p, s) = F (C.ζ p, s)) :
    IsOpen P₀ ∧ ContDiffOn ℝ 2 H (P₀ ×ˢ T₀) ∧
      ∀ p ∈ P₀, ∀ s ∈ T₀, 0 < deriv (fun t ↦ H (p,t)) s := by
  have h := radial_regular C hw
  have hm : MapsTo (fun z ↦ (C.ζ z.1,z.2)) (P₀ ×ˢ T₀) (O ×ˢ T₀) :=
    fun _ hz ↦ ⟨hz.1.2,hz.2⟩
  have hc := h.comp contDiffOn_fst (show MapsTo Prod.fst (P₀ ×ˢ T₀) (E ×ˢ C.I)
    from fun _ hz ↦ hz.1.1)
  refine ⟨h.continuousOn.isOpen_inter_preimage (ho.prod (C.interval.symm ▸ isOpen_Ioo)) hu,
    (hf.comp (hc.prodMk contDiffOn_snd) hm).congr (fun z hz ↦ hh _ hz.1 _ hz.2),?_⟩
  intro p h₁ s h₂
  have he : (fun t ↦ H (p,t)) =ᶠ[𝓝 s] (fun t ↦ F (C.ζ p,t)) :=
    (isOpen_Ioo.eventually_mem h₂).mono (fun t ht ↦ hh p h₁ t ht)
  rw [he.deriv_eq]
  exact hp _ h₁.2 s h₂

/-- Lemma 6.4 (nri:central, eq:central-domain).
The graph of H is obtained by quantifying the intermediate value ζ(y,R)
and testing the two original graphs in their coordinate order. -/
theorem height_graph (hd : C.S.DefSet E) (hw : E ⊆ C.W)
    (hf : DefHeight C.S (O ×ˢ T₀) (singletonCoord ∘ F))
    (hh : ∀ p ∈ P₀, ∀ s ∈ T₀, H (p, s) = F (C.ζ p, s)) :
    DefHeight C.S (P₀ ×ˢ T₀) (singletonCoord ∘ H) := by
  apply height_iff.mpr
  let m := C.m
  let d := m+1+1+1
  let L := tripleSplit m
  let z := fun t ↦ L (fstCoord (m+1+1) 1 t)
  let u := fun t ↦ last (m+1+1) 1 t 0
  have hx : Tuple (fun t ↦ (z t).1.1) := fun i ↦
    first (m+1+1) 1 ((i.castAdd 1).castAdd 1)
  have hr : Term (fun t ↦ (z t).1.2) := first (m+1+1) 1 (((0 : Fin 1).natAdd m).castAdd 1)
  have hs : Term (fun t ↦ (z t).2) := first (m+1+1) 1 ((0 : Fin 1).natAdd (m+1))
  have hg : C.S.DefScalar (L.symm '' (O ×ˢ T₀)) (F ∘ L) := height_iff.mp hf
  have h : Test C.S (fun t ↦ ∃ w : Point (m+1),
      ((z t).1 ∈ E ×ˢ C.I ∧ readPair w = C.ζ (z t).1) ∧
      (L.symm (readPair w,(z t).2) ∈ L.symm '' (O ×ˢ T₀) ∧
        u t = F (L (L.symm (readPair w,(z t).2))))) := by
    apply exists_point (Nat.succ_pos _) (Nat.succ_pos _)
    have hy : Tuple (fun t ↦ (readPair (last d (m+1) t)).1) :=
      fun i ↦ second d (m+1) (i.castAdd 1)
    have ht : Term (fun t ↦ (readPair (last d (m+1) t)).2) :=
      second d (m+1) ((0 : Fin 1).natAdd m)
    have hn := Nat.add_pos_left (Nat.succ_pos (m+1+1)) (m+1)
    refine (radial_test C hd hw hn (hx.lift _) (hr.lift _) hy ht).conj ?_
    exact scalar hg hn (Nat.succ_pos _) ((hy.cat ht.single).cat (hs.lift _).single)
      ((second (m+1+1) 1 0).lift _)
  apply scalar_of_test
  apply iff_test h
  intro t
  change _ ↔ fstCoord (m+1+1) 1 t ∈ L.symm '' (P₀ ×ˢ T₀) ∧ u t = H (z t)
  rw [show fstCoord (m+1+1) 1 t ∈ L.symm '' (P₀ ×ˢ T₀) ↔ z t ∈ P₀ ×ˢ T₀ from
    by rw [ContinuousLinearEquiv.image_eq_preimage_symm]; exact Iff.rfl]
  simp only [L.symm.injective.mem_set_image,ContinuousLinearEquiv.apply_symm_apply]
  constructor
  · rintro ⟨w,⟨he,hw'⟩,⟨ho,hs'⟩,hu⟩
    rw [hw'] at ho hu
    have hm : (z t).1 ∈ P₀ := ⟨he,ho⟩
    exact ⟨⟨hm,hs'⟩,hu.trans (hh _ hm _ hs').symm⟩
  · rintro ⟨⟨hp,hs'⟩,hu⟩
    refine ⟨Cap.pair (C.ζ (z t).1),?_⟩
    rw [read_pair]
    exact ⟨⟨hp.1,rfl⟩,⟨hp.2,hs'⟩,hu.trans (hh _ hp _ hs')⟩

#print axioms height_regular
#print axioms height_graph

end DefinableGradient.Return.Central
