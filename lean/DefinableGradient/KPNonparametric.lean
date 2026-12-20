module

public import DefinableGradient.KPDenseBase
public import DefinableGradient.KPSheets
public import DefinableGradient.KPCoincide
public import DefinableGradient.KPPatch
public import DefinableGradient.KPInduction
public import DefinableGradient.KPSelectExact

/-! # The single-set consequence of Kurdyka–Parusiński Proposition 1.4 -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
open scoped NNReal
namespace DefinableGradient.KP
open OMinimal Formula Minimum Cover

variable {m n : ℕ} {S : OMinimal} {E : Set (Point n)}

/-- Lemma 2.37 (pre:cover). Independent proof of the cited geometric input.
A finite set of L-regular cells meets every open section of the specified
projection with the given inverse bound. No definability of the test section
is needed. -/
theorem meet_sections (hm : 0 < m) (hd : S.DefSet E) (he : dimension E ≤ (m : EReal))
    (i : Fin m ↪ Fin n) {K : ℝ} (hk : 0 ≤ K) :
    ∃ T : Set (Set (Point n)), T.Finite ∧ (∀ W ∈ T, W ⊆ E ∧ Piece S W) ∧
      ∀ (U : Set (Point m)) (g : Point m → Point n), U.Nonempty → IsOpen U →
      MapsTo g U E → (∀ x ∈ U, select i (g x) = x) →
      (∀ x ∈ U, ∀ y ∈ U, ‖g x - g y‖ ≤ K * ‖x - y‖) →
      ∃ x ∈ U, g x ∈ ⋃₀ T := by
  obtain ⟨V,T,ho,hv,hdef,ht,hf,hs⟩ := sheets hm hd he i
  let _ := ht.to_subtype
  let F := fun (f : T) (x : Point m) ↦ (toLp 2 fun a ↦ f.val a x : Point n)
  have hlift (f : T) :=
    lift_controlled (F := F f) hm hk hd hdef ho (hf _ f.property) i
  choose A hA hw hhit using hlift
  refine ⟨⋃ f, A f,finite_iUnion hA,?_,?_⟩
  · intro W hW
    obtain ⟨f,hW⟩ := mem_iUnion.mp hW
    exact hw f W hW
  intro U g hn hu hmap hg hK
  have hlip : LipschitzOnWith ⟨K,hk⟩ g U :=
    lipschitzOnWith_iff_norm_sub_le.mpr fun _ hx _ hy ↦ hK _ hx _ hy
  obtain ⟨x,hx,hxu⟩ := hv.exists_mem_open hu hn
  have hmatch (y) (hy : y ∈ U ∩ V) : ∃ f ∈ T, ∀ a, f a y = g y a := by
    have hit : select i (g y) ∈ V := by rw [hg y hy.1]; exact hy.2
    simpa only [hg y hy.1] using hs _ (hmap hy.1) hit
  obtain ⟨f,hftmp⟩ := coincide ht (hu.inter ho) ⟨x,hxu,hx⟩
    (hlip.continuousOn.mono inter_subset_left)
    (fun f h a ↦ (hf f h a).2.continuousOn.mono inter_subset_right) hmatch
  obtain ⟨D,hft,hsD,hdo,hdn,hfg⟩ := hftmp
  let p : T := ⟨f,hft⟩
  have hag (y) (hy : y ∈ D) : F p y = g y := PiLp.ext (hfg y hy)
  have hsu := hsD.trans inter_subset_left
  obtain ⟨y,hy,hit⟩ := hhit p D (hsD.trans inter_subset_right) hdo hdn
    (fun y hy ↦ (hag y hy).symm ▸ hmap (hsu hy))
    (fun y hy ↦ by rw [hag y hy]; exact hg _ (hsu hy))
    (fun y hy z hz ↦ by rw [hag y hy,hag z hz]; exact hK _ (hsu hy) _ (hsu hz))
  rw [hag y hy] at hit
  exact ⟨y,hsu hy,sUnion_mono (subset_iUnion A p) hit⟩

/-- Lemma 2.37 (pre:cover), external KP input. An immersed patch of
the original dimension in the residual set would be hit by the family
chosen for at least one of the finitely many coordinate projections. -/
theorem remove_patches (hm : 0 < m) (hmn : m < n)
    (hd : S.DefSet E) (he : dimension E ≤ (m : EReal)) :
    ∃ T : Set (Set (Point n)), T.Finite ∧
      (∀ W ∈ T, W ⊆ E ∧ Piece S W) ∧ ¬ Patch (E \ ⋃₀ T) m := by
  obtain ⟨K,hK,hpatch⟩ := patch_bound hmn.le
  choose A hA hw hhit using fun i ↦ meet_sections hm hd he i hK.le
  refine ⟨⋃ i, A i,finite_iUnion hA,?_,?_⟩
  · intro W hW
    obtain ⟨i,hW⟩ := mem_iUnion.mp hW
    exact hw i W hW
  intro hp
  obtain ⟨i,U,g,hn,ho,hg,hs,hb⟩ := hpatch _ hp
  obtain ⟨x,hx,hit⟩ := hhit i U g hn ho (hg.mono_right sdiff_subset) hs hb
  exact (hg hx).2 (sUnion_mono (subset_iUnion A i) hit)

/-- Lemma 2.37 (pre:cover). The required single-set
consequence of KP Proposition 1.4. A definable set with empty interior
is exactly a finite union of definable nonempty rotated L-regular cells.
Independent proof of the external result, by descending dimension. -/
theorem proposition14_needed (hd : S.DefSet E) (hi : interior E = ∅) : Exact S E :=
  induction_exact remove_patches hd hi

#print axioms meet_sections
#print axioms remove_patches
#print axioms proposition14_needed

end DefinableGradient.KP
