module

public import DefinableGradient.ExteriorCutsMax

/-! # The exterior time filter and the uniform cut dichotomy -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Excursions.Exterior
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits

variable (C : Data) {a b : Point C.m → ℝ} {l p c : ℝ} {D G : Set ℝ}

/-- Lemma 4.3(i) (lem:exterior, eq:exterior-filter).
Every generator meets every late set, by 4.2(i) for a nonzero
generator. Intersections use the maximum width. -/
theorem time_filter : IsTimeFilter C.J C.exterior := by
  refine ⟨C.time.nonempty,C.time.isOpen,C.time.ordConnected,fun h ↦ h.1,?_,
    fun _ h ↦ C.inclusion (C.time.tail _ h),?_,?_⟩
  · rintro ⟨_,a,ha,G,hG,hsub⟩
    rcases ha with rfl|ha
    · rw [C.cut_zero] at hsub
      exact C.time.proper (C.time.upward (C.time.inter hG C.visits.1) hsub (empty_subset _))
    let u := fun t ↦ (a (C.B t))⁻¹ • C.n t
    have hr := (visits_original C a ha u (fun _ _ ↦ rfl)).1 1 zero_lt_one
    apply hr
    refine C.time.upward hG ?_ sdiff_subset
    intro t ht
    refine ⟨C.time.domain hG ht,fun h ↦ hsub ⟨ht,h.1,?_⟩⟩
    have hp := ha.1.1 _ (C.tube.1 (C.coords _ h.1).1).1
    rw [WidthVisits.radius C ha (u := u) (fun _ _ ↦ rfl) h.1,one_mul]
    exact le_mul_of_one_le_right hp.le h.2.le
  · rintro D E ⟨hD,a,ha,G,hG,h⟩ ⟨_,b,hb,H,hH,h'⟩
    obtain ⟨f,hf,he⟩ := meet C ha hb
    refine ⟨inter_subset_left.trans hD,f,hf,_,C.time.inter hG hH,?_⟩
    rw [← he]
    exact fun _ ht ↦ ⟨h ⟨ht.1.1,ht.2.1⟩,h' ⟨ht.1.2,ht.2.2⟩⟩
  · rintro D E ⟨_,a,ha,G,hG,h⟩ hs hE
    exact ⟨hE,a,ha,G,hG,h.trans hs⟩

/-- Lemma 4.3 (lem:exterior, eq:exterior-cuts). A positive rescaling
of an accessed width gives the desired cut at unit threshold. -/
theorem cut_mem (ha : a ∈ C.accessed) (hc : 0 < c) : C.cut a c ∈ C.exterior := by
  refine ⟨fun _ h ↦ C.time.domain C.visits.1 h.1,_,Or.inr (scale C ha hc),
    _,C.visits.1,?_⟩
  exact fun _ h ↦ ⟨h.1,by simpa only [one_mul] using h.2.2⟩

/-- Lemma 4.3(ii) (lem:exterior, eq:exterior-cuts). The same decision
works for every positive threshold. -/
theorem dichotomy (ha : a ∈ C.widths) :
    (∀ c : ℝ, 0 < c → C.cut a c ∈ C.exterior) ∨
      (∀ c : ℝ, 0 < c → C.J \ C.cut a c ∈ C.exterior) := by
  by_cases h : a ∈ C.accessed
  · exact Or.inl (fun _ hc ↦ cut_mem C h hc)
  exact (no_cut C ha h).imp (fun hh _ hc ↦ C.inclusion (hh _ hc))
    (fun hh _ hc ↦ C.inclusion (hh _ hc))

#print axioms time_filter
#print axioms cut_mem
#print axioms dichotomy

end DefinableGradient.Excursions.Exterior
