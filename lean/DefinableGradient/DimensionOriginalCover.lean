module

public import DefinableGradient.DimensionOriginalLine

/-! # Full dimension in covers by definable sets -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Boundary
open OMinimal Time Blocks

/-- Lemma 2.30 (lem:complete, dimension theorem). In any countable
cover of a nonempty open set by definable sets, some member has full
dimension there. The induction is on the number of coordinates. The
open set being covered need not itself be definable. -/
theorem full_in_cover (S : OMinimal) (m : ℕ) :
    ∀ {ι : Type} [Countable ι] (E : ι → Set (Point m)), (∀ i, S.DefSet (E i)) →
    ∀ U : Set (Point m), IsOpen U → U.Nonempty → (∀ x ∈ U, ∃ i, x ∈ E i) →
    ∃ i, (U ∩ interior (E i)).Nonempty := by
  induction m with
  | zero =>
    intro ι _ E hd U ho hn hc
    obtain ⟨x, hx⟩ := hn
    obtain ⟨i, hi⟩ := hc x hx
    have he : E i = univ := eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hi
    exact ⟨i, x, hx, by simp [he]⟩
  | succ m ih =>
    intro ι _ E hd U ho hn hc
    obtain ⟨w, hw⟩ := hn
    obtain ⟨⟨x, t⟩, rfl⟩ := (splitHomeo m).surjective w
    have hn : splitHomeo m ⁻¹' U ∈ 𝓝 (x, t) :=
      (ho.preimage (splitHomeo m).continuous).mem_nhds hw
    obtain ⟨D, hD, V, hV, hs⟩ := mem_nhds_prod_iff.mp hn
    obtain ⟨a, b, ht, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
    let K := {p : ι × ℚ × ℚ // p.2.1 < p.2.2 ∧
      Ioo (p.2.1 : ℝ) p.2.2 ⊆ Ioo a b}
    let A := fun p : K ↦ {y | ∀ r ∈ Ioo (p.val.2.1 : ℝ) p.val.2.2,
      splitHomeo m (y, r) ∈ E p.val.1}
    have hA : ∀ p, S.DefSet (A p) := fun p ↦ interval_test (hd _) _ _
    have hcov : ∀ y ∈ interior D, ∃ p, y ∈ A p := by
      intro y hy
      let T := fun i ↦ {r | splitHomeo m (y, r) ∈ E i}
      have hT : ∀ i, FiniteConvexUnion (T i) := fun i ↦ vertical_def S (hd i) y
      obtain ⟨i, p, q, hpq, h⟩ := interval_cover (ht.1.trans ht.2) T hT
        (fun r hr ↦ hc _ (hs ⟨interior_subset hy, hab hr⟩))
      exact ⟨⟨(i, p, q), hpq, h.trans inter_subset_left⟩, fun _ hr ↦ (h hr).2⟩
    obtain ⟨p, y, hy, hp⟩ := ih A hA _ isOpen_interior
      ⟨x, mem_interior_iff_mem_nhds.mpr hD⟩ hcov
    let I := Ioo (p.val.2.1 : ℝ) p.val.2.2
    obtain ⟨r, hr⟩ : I.Nonempty := nonempty_Ioo.mpr (by exact_mod_cast p.property.1)
    refine ⟨p.val.1, splitHomeo m (y, r), hs ⟨interior_subset hy, hab (p.property.2 hr)⟩, ?_⟩
    have sub : splitHomeo m '' (interior (A p) ×ˢ I) ⊆ E p.val.1 := by
      rintro _ ⟨⟨z, s⟩, ⟨hz, hs⟩, rfl⟩
      exact interior_subset (s := A p) hz s hs
    exact interior_maximal sub ((splitHomeo m).isOpenMap _ (isOpen_interior.prod isOpen_Ioo))
      (mem_image_of_mem _ ⟨hp, hr⟩)

#print axioms full_in_cover

end DefinableGradient.Boundary
