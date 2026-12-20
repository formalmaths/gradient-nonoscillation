module

public import DefinableGradient.CoverBandLift
public import DefinableGradient.CoverDirectedCylinder

/-! # Combining transverse directions on the frontier of a band -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Cover
open Formula Minimum OMinimal

/-- Lemma 2.37 (pre:cover), a boundary point over the interior of an
open base must lie on an endpoint graph. The closure gives weak height
inequalities, and both cannot be strict at an active pair of endpoints. -/
theorem frontier_band_subset {m : ℕ} {B : Set (Point m)} {a b : Bool}
    {f g : Point m → ℝ} (ho : IsOpen B) (hc : ContinuousOn f B) (he : ContinuousOn g B)
    {z : Point (m + 1)} (hz : z ∈ frontier (band B a b f g)) :
    fstCoord m 1 z ∈ frontier B ∨
    z ∈ (fun y ↦ concatenate y (singletonCoord (f y))) '' B ∨
    z ∈ (fun y ↦ concatenate y (singletonCoord (g y))) '' B := by
  have hp : ContinuousAt (fstCoord m 1) z := (splitHomeo m).symm.continuous.fst.continuousAt
  have ht : ContinuousAt (fun w : Point (m + 1) ↦ w (Fin.last m)) z :=
    (splitHomeo m).symm.continuous.snd.continuousAt
  by_cases hx : fstCoord m 1 z ∈ B
  · right
    have hsplit : concatenate (fstCoord m 1 z) (singletonCoord (z (Fin.last m))) = z :=
      (splitHomeo m).apply_symm_apply z
    by_cases hf : f (fstCoord m 1 z) = z (Fin.last m)
    · exact Or.inl ⟨_,hx,by dsimp only; rw [hf]; exact hsplit⟩
    by_cases hg : z (Fin.last m) = g (fstCoord m 1 z)
    · exact Or.inr ⟨_,hx,by dsimp only; rw [← hg]; exact hsplit⟩
    exfalso
    apply hz.2
    rw [(band_open ho a b hc he).interior_eq]
    have : (𝓝[band B a b f g] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz.1
    have h := ht.continuousWithinAt (s := band B a b f g)
    refine mem_band.mpr ⟨hx,?_,?_⟩
    · intro ha
      have hc' := ((hc.continuousAt (ho.mem_nhds hx)).comp hp).continuousWithinAt
        (s := band B a b f g)
      exact lt_of_le_of_ne (le_of_tendsto_of_tendsto hc' h
        (Eventually.mono (eventually_mem_nhdsWithin) fun _ hw ↦ ((mem_band.mp hw).2.1 ha).le)) hf
    · intro hb
      have he' := ((he.continuousAt (ho.mem_nhds hx)).comp hp).continuousWithinAt
        (s := band B a b f g)
      exact lt_of_le_of_ne (le_of_tendsto_of_tendsto h he'
        (Eventually.mono (eventually_mem_nhdsWithin) fun _ hw ↦ ((mem_band.mp hw).2.2 hb).le)) hg
  · left
    refine ⟨closure_mono ?_ (mem_closure_image hp hz.1),fun h ↦ hx (interior_subset h)⟩
    rintro _ ⟨w,hw,rfl⟩
    exact (mem_band.mp hw).1

#print axioms frontier_band_subset

/-- Lemma 2.37 (pre:cover), combine the transverse pieces of the base
frontier with two transverse graphs. Missing ends need no additional pieces. -/
theorem directed_band {S : OMinimal} {m : ℕ} {B : Set (Point m)} {a b : Bool}
    {f g : Point m → ℝ} {u : Point m} {t K : ℝ}
    (hm : 0 < m) (hd : S.DefSet B) (ho : IsOpen B)
    (hf : S.DefScalar univ f) (hg : S.DefScalar univ g)
    (hc : ContinuousOn f B) (he : ContinuousOn g B)
    (hu : Directed S B u) (hk : 0 < K)
    (ht : ∀ x ∈ B, Transverse ((fun y ↦ concatenate y (singletonCoord (f y))) '' B)
        (concatenate u (singletonCoord t)) K (concatenate x (singletonCoord (f x))) ∧
      Transverse ((fun y ↦ concatenate y (singletonCoord (g y))) '' B)
        (concatenate u (singletonCoord t)) K (concatenate x (singletonCoord (g x)))) :
    Directed S (band B a b f g) (concatenate u (singletonCoord t)) := by
  obtain ⟨hu',P,hP,hcover,hA⟩ := hu
  let F := (fun y ↦ concatenate y (singletonCoord (f y))) '' B
  let G := (fun y ↦ concatenate y (singletonCoord (g y))) '' B
  let C := fun A ↦ fstCoord m 1 ⁻¹' A
  refine ⟨?_,insert F (insert G (C '' P)),((hP.image C).insert G).insert F,?_,?_⟩
  · intro h
    have h' := congrArg (fstCoord m 1) h
    rw [fstCoord_concat] at h'
    exact hu' h'
  · intro z hz
    rcases frontier_band_subset ho hc he hz with h|h|h
    · obtain ⟨A,hA',hz'⟩ := hcover h
      exact ⟨C A,Or.inr (Or.inr (mem_image_of_mem C hA')),hz'⟩
    · exact ⟨F,Or.inl rfl,h⟩
    · exact ⟨G,Or.inr (Or.inl rfl),h⟩
  · rintro A (rfl|rfl|⟨D,hD,rfl⟩)
    · refine ⟨S.defMap_subset hm one_pos hf hd (subset_univ _),K,hk,?_⟩
      rintro _ ⟨x,hx,rfl⟩
      exact (ht x hx).1
    · refine ⟨S.defMap_subset hm one_pos hg hd (subset_univ _),K,hk,?_⟩
      rintro _ ⟨x,hx,rfl⟩
      exact (ht x hx).2
    · obtain ⟨hd',L,hL,hT⟩ := hA D hD
      exact ⟨(first m 1).mem (Nat.succ_pos _) hm hd',L,hL,fun _ hw ↦
        Transverse.cylinder hL (hT _ hw) t⟩

#print axioms directed_band

end DefinableGradient.Cover
