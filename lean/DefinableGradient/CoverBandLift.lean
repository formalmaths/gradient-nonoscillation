module

public import DefinableGradient.CoverDense
public import DefinableGradient.CoverVerticalPiece

/-! # Definable open bands and refinement along their bases -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Cover

open OMinimal Formula Minimum
variable {m : ℕ} {S : OMinimal} {D : Set (Point m)} {f g : Point m → ℝ} {a b : Bool}
  {P : Set (Point m) → Prop} {Q : Set (Point (m + 1)) → Prop}

/-- Lemma 2.37 (pre:cover), membership in a band in the original coordinates. -/
theorem mem_band {z : Point (m + 1)} : z ∈ band D a b f g ↔ fstCoord m 1 z ∈ D ∧
    (a = true → f (fstCoord m 1 z) < z (Fin.last m)) ∧
    (b = true → z (Fin.last m) < g (fstCoord m 1 z)) := by
  constructor
  · rintro ⟨x,hx,t,hl,hr,rfl⟩
    have h : concatenate x (singletonCoord t) (Fin.last m) = t :=
      Fin.append_right _ _ (0 : Fin 1)
    rw [fstCoord_concat,h]
    exact ⟨hx,hl,hr⟩
  · rintro ⟨hx,hl,hr⟩
    exact ⟨_,hx,_,hl,hr,((splitHomeo m).apply_symm_apply z).symm⟩

/-- Lemma 2.37 (pre:cover), definability with either endpoint optional. -/
theorem band_def (hm : 0 < m) (hd : S.DefSet D) (a b : Bool)
    (hf : S.DefScalar univ f) (hg : S.DefScalar univ g) : S.DefSet (band D a b f g) := by
  have hflag (q : Bool) (n : ℕ) : Test S (fun _ : Point n ↦ q = true) := by
    cases q
    · simpa using (Test.true_test S n).neg
    · simpa using Test.true_test S n
  have h : Test S (fun z : Point (m + 1) ↦ ∃ u v : ℝ,
      u = f (fstCoord m 1 z) ∧ v = g (fstCoord m 1 z) ∧
      (a = true → u < z (Fin.last m)) ∧ (b = true → z (Fin.last m) < v)) := by
    apply exists_real (Nat.succ_pos _)
    apply exists_real (Nat.succ_pos _)
    have hx := ((first m 1).lift 1).lift 1
    have ht := ((second m 1 0).lift 1).lift 1
    have hu := (second (m + 1) 1 0).lift 1
    have hv := second (m + 1 + 1) 1 0
    have h1 := scalar hf (Nat.succ_pos _) hm hx hu
    have h2 := scalar hg (Nat.succ_pos _) hm hx hv
    simp only [mem_univ,true_and] at h1 h2
    exact h1.conj (h2.conj ((both (hflag a _) (hu.lt ht S)).conj
      (both (hflag b _) (ht.lt hv S))))
  apply iff_test (((first m 1).mem (Nat.succ_pos _) hm hd).conj h)
  intro z
  refine Iff.trans ?_ (mem_band (z := z) (a := a) (b := b) (D := D) (f := f) (g := g)).symm
  simp

/-- Lemma 2.37 (pre:cover), openness for continuous endpoint functions. -/
theorem band_open (ho : IsOpen D) (a b : Bool) (hf : ContinuousOn f D)
    (hg : ContinuousOn g D) : IsOpen (band D a b f g) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨hx,hl,hr⟩ := mem_band.mp hz
  have h : ContinuousAt (fstCoord m 1) z := (splitHomeo m).symm.continuous.fst.continuousAt
  have ht : ContinuousAt (fun w : Point (m + 1) ↦ w (Fin.last m)) z :=
    (splitHomeo m).symm.continuous.snd.continuousAt
  have l : ∀ᶠ w in 𝓝 z, a = true → f (fstCoord m 1 w) < w (Fin.last m) := by
    by_cases ha : a = true
    · exact (tendsto_order.1 (show Tendsto (fun w ↦ w (Fin.last m) - f (fstCoord m 1 w))
        (𝓝 z) (𝓝 _) from ht.sub ((hf.continuousAt (ho.mem_nhds hx)).comp h))).1 0
        (sub_pos.mpr (hl ha)) |>.mono fun _ hw _ ↦ sub_pos.mp hw
    · simp [ha]
  have r : ∀ᶠ w in 𝓝 z, b = true → w (Fin.last m) < g (fstCoord m 1 w) := by
    by_cases hb : b = true
    · exact (tendsto_order.1 (show Tendsto (fun w ↦ g (fstCoord m 1 w) - w (Fin.last m))
        (𝓝 z) (𝓝 _) from ((hg.continuousAt (ho.mem_nhds hx)).comp h).sub ht)).1 0
        (sub_pos.mpr (hr hb)) |>.mono fun _ hw _ ↦ sub_pos.mp hw
    · simp [hb]
  exact ((h.eventually (ho.eventually_mem hx)).and (l.and r)).mono fun _ hw ↦ mem_band.mpr hw

/-- Lemma 2.37 (pre:cover), a refinement of the base gives sub-bands. -/
theorem band_mono {W : Set (Point m)} (hw : W ⊆ D) : band W a b f g ⊆ band D a b f g := by
  rintro _ ⟨x,hx,t,hl,hr,rfl⟩
  exact ⟨x,hw hx,t,hl,hr,rfl⟩

/-- Lemma 2.37 (pre:cover), dense refinement lifts because the height can
be held fixed locally, even with an infinite endpoint. -/
theorem lift_band (hp : DensePieces P D) (hf : ContinuousOn f D) (hg : ContinuousOn g D)
    (hq : ∀ W, W ⊆ D → P W → Q (band W a b f g)) : DensePieces Q (band D a b f g) := by
  obtain ⟨T,hT,hh,hs⟩ := hp
  let F := fun W ↦ band W a b f g
  refine ⟨F '' T,hT.image _,?_,?_⟩
  · rintro _ ⟨W,hW,rfl⟩
    exact ⟨band_mono (hh W hW).1,hq W (hh W hW).1 (hh W hW).2⟩
  rintro _ ⟨x,hx,t,hl,hr,rfl⟩
  have hsub : ⋃₀ T ⊆ D := sUnion_subset fun W h ↦ (hh W h).1
  have : (𝓝[⋃₀ T] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hs hx)
  have l : ∀ᶠ y in 𝓝[⋃₀ T] x, a = true → f y < t := by
    by_cases ha : a = true
    · exact (((hf x hx).mono hsub).eventually (gt_mem_nhds (hl ha))).mono fun _ hy _ ↦ hy
    · simp [ha]
  have r : ∀ᶠ y in 𝓝[⋃₀ T] x, b = true → t < g y := by
    by_cases hb : b = true
    · exact (((hg x hx).mono hsub).eventually (lt_mem_nhds (hr hb))).mono fun _ hy _ ↦ hy
    · simp [hb]
  apply mem_closure_iff.mpr
  intro U hu hxu
  have hc : Continuous (fun y : Point m ↦ concatenate y (singletonCoord t)) :=
    (splitHomeo m).continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨y,hy,⟨W,hw,hyw⟩,hyl,hyr⟩ :=
    ((hc.continuousWithinAt.eventually (hu.eventually_mem hxu)).and
      ((show ∀ᶠ y in 𝓝[⋃₀ T] x, y ∈ ⋃₀ T from self_mem_nhdsWithin).and (l.and r))).exists
  exact ⟨_,hy,F W,mem_image_of_mem _ hw,y,hyw,t,hyl,hyr,rfl⟩

#print axioms lift_band
#print axioms mem_band
#print axioms band_mono
#print axioms band_def
#print axioms band_open

end DefinableGradient.Cover
