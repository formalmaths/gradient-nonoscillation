module

public import DefinableGradient.BandCellsRefine

/-! # Interior of sections and open strips -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart Cover

open ScalarCounts
variable {d q : ℕ} {U : Set (Point d)} {h : Fin q → Point d → ℝ}

/-- Lemma 3.24 (lem:band-cells, it:parameter-open-fiber).
A graph has empty interior by variation in the last variable. -/
theorem thin_section (i : Fin q) : interior (stackSection U h i) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  have he := (in_section.mp (interior_subset hz)).2
  let x := fstCoord d 1 z
  let t := z (Fin.last d)
  have hh : Continuous (fun r ↦ concatenate x (singletonCoord r)) :=
    (splitHomeo d).continuous.comp (continuous_const.prodMk continuous_id)
  have h0 : concatenate x (singletonCoord t) = z := (splitHomeo d).apply_symm_apply z
  have hev : ∀ᶠ r in 𝓝[>] t, concatenate x (singletonCoord r) ∈ stackSection U h i :=
    (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (show ∀ᶠ w in 𝓝 (concatenate x (singletonCoord t)), w ∈ stackSection U h i by
        rw [h0]; exact mem_interior_iff_mem_nhds.mp hz)
  obtain ⟨r,hr,hrt⟩ := (hev.and self_mem_nhdsWithin).exists
  have e := (in_section.mp hr).2
  rw [fstCoord_concat] at e
  have er : concatenate x (singletonCoord r) (Fin.last d) = r := Fin.append_right _ _ (0 : Fin 1)
  exact (show t < r from hrt).ne (he.trans (e.symm.trans er))

/-- Lemma 3.24 (lem:band-cells). A band over an exceptional base
still has empty interior, by openness of the coordinate projection. -/
theorem thin_strip (hu : interior U = ∅) (k : Fin (q + 1)) :
    interior (stackBand U h k) = ∅ := by
  have hp : IsOpenMap (fstCoord d 1) :=
    isOpenMap_fst.comp (splitHomeo d).symm.isOpenMap
  have hs : fstCoord d 1 '' interior (stackBand U h k) ⊆ U := by
    rintro _ ⟨z,hz,rfl⟩
    exact (in_strip.mp (interior_subset hz)).1
  have hi := interior_maximal hs (hp _ isOpen_interior)
  rw [hu] at hi
  exact eq_empty_iff_forall_notMem.mpr fun _ hz ↦ hi (mem_image_of_mem _ hz)

/-- Lemma 3.24 (lem:band-cells). Open strips over an open slice.
Each endpoint condition is imposed only when that endpoint exists. -/
theorem open_strip (hu : IsOpen U) (hc : ∀ i, ContinuousOn (h i) U) (k : Fin (q + 1)) :
    IsOpen (stackBand U h k) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨hx,hl,hr⟩ := in_strip.mp hz
  have hp : ContinuousAt (fstCoord d 1) z := (splitHomeo d).symm.continuous.fst.continuousAt
  have ht : ContinuousAt (fun w ↦ w (Fin.last d)) z :=
    (splitHomeo d).symm.continuous.snd.continuousAt
  have hh (i) : ContinuousAt (fun w ↦ h i (fstCoord d 1 w)) z :=
    ((hc i).continuousAt (hu.mem_nhds hx)).comp hp
  have hL : ∀ᶠ w in 𝓝 z, ∀ i : Fin q, i.val + 1 = k.val →
      h i (fstCoord d 1 w) < w (Fin.last d) := by
    apply eventually_all.mpr
    intro i
    by_cases hi : i.val + 1 = k.val
    · exact ((hh i).eventually_lt ht (hl i hi)).mono fun _ hw _ ↦ hw
    · simp [hi]
  have hR : ∀ᶠ w in 𝓝 z, ∀ i : Fin q, i.val = k.val →
      w (Fin.last d) < h i (fstCoord d 1 w) := by
    apply eventually_all.mpr
    intro i
    by_cases hi : i.val = k.val
    · exact (ht.eventually_lt (hh i) (hr i hi)).mono fun _ hw _ ↦ hw
    · simp [hi]
  exact ((hp.eventually (hu.eventually_mem hx)).and (hL.and hR)).mono fun _ hw ↦
    in_strip.mpr hw

#print axioms thin_section
#print axioms thin_strip
#print axioms open_strip

end DefinableGradient.Levels.BandCells
