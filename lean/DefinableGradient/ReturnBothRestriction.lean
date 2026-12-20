module

public import DefinableGradient.ReturnBothChoice

/-! # Excluding missing heights by complete open type -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.Both
open OMinimal Formula Minimum NormalChart Time Excursions

variable (C : Excursions.Data) {J L : Set ℝ} {W V : Set (Point C.m)}
  {O : Set (Point (C.m + 1))} {I : Point (C.m + 1) → Set ℝ}
  {ζ : Point C.m × ℝ → Point (C.m + 1)} {E E₁ E₂ : Point C.m → ℝ}
  {c : ℝ → Point C.m} {R : ℝ → ℝ} {ε : ℝ}

local notation "H₀" => Icc (1 / 2 : ℝ) 1

/-- Lemma 6.2 (nri:legs, def:base). The dimension clause of complete
open type retains a definable restriction with small complement. -/
theorem retain (hw : W ∈ C.baseFamily) (hv : C.S.DefSet V) (hs : V ⊆ W)
    (hd : dimension (W \ V) < (C.m : EReal)) : V ∈ C.baseFamily := by
  have hn := (C.complete _ (C.S.difference hw.2.1 hv)).2 hd
  refine ⟨hs.trans hw.1,hv,C.time.upward (C.time.inter hw.2.2 hn) ?_
    (fun _ h ↦ C.time.domain C.visits.1 h.1)⟩
  intro t ht
  exact ⟨ht.1.1,by_contra fun h ↦ ht.2.2 ⟨ht.1.1,ht.1.2,h⟩⟩

/-- Lemma 6.2 (nri:legs, after eq:return-side-hit). A retained open
choice of missing heights would contradict the graph hit. Completeness
decides against all the exceptional bases, and the interior of their
relative complement is still retained. -/
theorem full_side {P : Set (Point C.m × ℝ)} (hw : W ∈ C.baseFamily)
    (hd : DefProduct C.S P)
    (hhit : ∀ V ∈ C.baseFamily, IsOpen V → V ⊆ W → ∀ α : Point C.m → ℝ,
      C.S.DefScalar V α → ContinuousOn α V → MapsTo α V H₀ → ∃ y ∈ V, (y, α y) ∈ P) :
    ∃ W' ∈ C.baseFamily, IsOpen W' ∧ W' ⊆ W ∧ W' ×ˢ H₀ ⊆ P := by
  obtain ⟨hn,V,hs,ho,hv,hsmall,α,hα,hc,hmiss⟩ := missing_choice hw.2.1 hd
  have hN : missing W P ∉ C.baseFamily := by
    intro h
    have hV := retain C h hv hs hsmall
    obtain ⟨y,hy,hit⟩ := hhit V hV ho (fun _ h' ↦ (hs h').1) α hα hc
      (fun _ hy ↦ (hmiss _ hy).1)
    exact (hmiss y hy).2 hit
  have hlate := (C.complete _ hn).1.resolve_left fun h ↦ hN ⟨fun _ h' ↦ hw.1 h'.1,hn,h⟩
  have hgood : W \ missing W P ∈ C.baseFamily := by
    refine ⟨sdiff_subset.trans hw.1,C.S.difference hw.2.1 hn,
      C.time.upward (C.time.inter hw.2.2 hlate) ?_ (fun _ h ↦ C.time.domain C.visits.1 h.1)⟩
    exact fun _ h ↦ ⟨h.1.1,h.1.2,fun h' ↦ h.2.2 ⟨h.1.1,h'⟩⟩
  have hi := retain C hgood (C.S.interior_def hgood.2.1) interior_subset
    (Boundary.small_of_interior _ (eq_empty_of_forall_notMem fun _ h ↦
      (interior_subset h).2 (interior_mono sdiff_subset h)))
  refine ⟨_,hi,isOpen_interior,interior_subset.trans sdiff_subset,?_⟩
  rintro ⟨y,v⟩ ⟨hy,hv'⟩
  have h := interior_subset hy
  exact by_contra fun h' ↦ h.2 ⟨h.1,v,hv',h'⟩

/-- Lemma 6.2 (nri:legs, eq:return-side). Apply the graph hit to the
definable side test for one of the two signs. -/
theorem open_side (hw : W ∈ C.baseFamily)
    (hI : DefProduct C.S {p : Point (C.m + 1) × ℝ | p.1 ∈ O ∧ p.2 ∈ I p.1})
    (hζ : Cap.DefGraph C.S (W ×ˢ H₀) ζ) (hE : C.S.DefScalar W E)
    (hJ : J ⊆ C.Q ⁻¹' O) (hc : ContinuousOn c L) (hR : ContinuousOn R L)
    (hQ : ∀ t ∈ L, R t ∈ H₀ → C.Q t = ζ (c t, R t))
    (hfilter : ∀ V ∈ C.baseFamily, (L ∩ c ⁻¹' V) ∪ (C.J \ L) ∈ C.𝓓)
    (ha : ∀ G ∈ C.𝓓, arc C G (component C J I) L c R ε E) :
    ∃ W' ∈ C.baseFamily, IsOpen W' ∧ W' ⊆ W ∧ W' ×ˢ H₀ ⊆ side W O ζ I ε E := by
  apply full_side C hw (side_def hI hζ ε hE).1
  intro V hv _ hs α _ hα hm
  obtain ⟨θ,hθ,_,hh⟩ := graph_hit C hJ hc hR hQ hfilter ha hv hs hα hm
  exact ⟨c θ,hθ.2,hh⟩

#print axioms retain
#print axioms full_side
#print axioms open_side

end DefinableGradient.Return.Both
