module

public import DefinableGradient.QuadraticSelectSets
public import DefinableGradient.FiberDomainBase

/-! # Choosing a finite upper bound off the bad set -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Barrier
open OMinimal Minimum Formula Cover Generic NormalChart
variable {S : OMinimal} {m k : ℕ} {U : Set (Point m)}
    {width ε : Point m → ℝ} {H : Point (m + k) → ℝ} {p : Point (m + k) → Point k}

/-- Lemma 2.55 (nri:s2:quadratic), nri:s2:bad, the real-threshold test for the infinite
extended-real supremum over exactly the punctured closed ball. -/
theorem bad_iff_sup {x : Point m} :
    x ∈ bad U width ε H p ↔ x ∈ U ∧
      (⨆ y : {y : Point k // 0 < ‖y‖ ∧ ‖y‖ ≤ width x}, (quotient ε H p x y : EReal)) = ⊤ := by
  apply and_congr_right
  intro _
  constructor
  · intro h
    by_contra hn
    obtain ⟨M,hM,_⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr hn)
    obtain ⟨y,hy,hr,hh⟩ := h M
    have he := le_iSup (fun t : {t : Point k // 0 < ‖t‖ ∧ ‖t‖ ≤ width x} ↦
      (quotient ε H p x t : EReal)) ⟨y,hy,hr⟩
    exact (EReal.coe_lt_coe_iff.mpr hh).not_ge (he.trans hM.le)
  · intro h M
    obtain ⟨y,hy⟩ := lt_iSup_iff.mp (h ▸ EReal.coe_lt_top M)
    exact ⟨y,y.property.1,y.property.2,EReal.coe_lt_coe_iff.mp hy⟩

/-- Lemma 2.55 (nri:s2:quadratic). A pair consists of a positive upper
bound for the punctured quotient and the chosen radius of the closed ball. -/
def UpperPair (U : Set (Point m)) (width ε : Point m → ℝ) (H : Point (m + k) → ℝ)
    (p : Point (m + k) → Point k) (x : Point m) : Set (Point 2) :=
  {v | x ∈ U ∧ 0 < v 0 ∧ v 1 = width x ∧
    ¬ ∃ y : Point k, 0 < ‖y‖ ∧ ‖y‖ ≤ width x ∧ v 0 < quotient ε H p x y}

/-- Lemma 2.55 (nri:s2:quadratic). Negating the
infinite-supremum condition gives a finite upper bound for every nonzero y. -/
theorem upper_nonempty {x : Point m} (hx : x ∈ U \ bad U width ε H p) :
    (UpperPair U width ε H p x).Nonempty := by
  have h := not_forall.mp (show ¬ ∀ M : ℝ, ∃ y : Point k,
      0 < ‖y‖ ∧ ‖y‖ ≤ width x ∧ M < quotient ε H p x y from fun h ↦ hx.2 ⟨hx.1,h⟩)
  obtain ⟨M,hM⟩ := h
  refine ⟨toLp 2 ![max M 1,width x],hx.1,zero_lt_one.trans_le (le_max_right _ _),rfl,?_⟩
  rintro ⟨y,hy,hr,hh⟩
  exact hM ⟨y,hy,hr,(le_max_left M 1).trans_lt hh⟩

/-- Lemma 2.55 (nri:s2:quadratic), after removing the bad set its
complement has dense definable interior. Choose both coefficients and
restrict them to the same dense open continuity locus. -/
theorem smooth_upper_pair (hu : IsOpen U) (hU : S.DefSet U)
    (hE : S.DefSet (bad U width ε H p)) (hsmall : dimension (bad U width ε H p) < (m : EReal))
    (hpair : Fibers S (UpperPair U width ε H p)) :
    ∃ V ⊆ U \ bad U width ε H p, IsOpen V ∧ S.DefSet V ∧ dimension (U \ V) < (m : EReal) ∧
      ∃ f : Point m → Point 2, S.DefMap V f ∧ ContinuousOn f V ∧
      ∀ x ∈ V, f x ∈ UpperPair U width ε H p x := by
  let E := bad U width ε H p
  let B := interior (U \ E)
  have hB : Good S U B := by
    apply good_interior hu sdiff_subset (S.difference hU hE)
    intro T ht ho hn
    obtain ⟨x,hx,hxt⟩ := (interior_eq_empty_iff_dense_compl.mp
      (Boundary.small_interior E hsmall)).exists_mem_open ho hn
    exact ⟨x,hxt,ht hxt,hx⟩
  have hnon (x) (hx : x ∈ B) := upper_nonempty (interior_subset hx)
  have hf : ∃ f : Point m → Point 2, S.DefMap B f ∧ ∀ x ∈ B, f x ∈ UpperPair U width ε H p x := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · classical
      let f := fun x ↦ if hx : x ∈ B then (hnon x hx).choose else 0
      exact ⟨f,RankAux.point_def S B f,fun x hx ↦ by
        simpa only [f,dite_eq_left hx] using (hnon x hx).choose_spec⟩
    · exact hpair.choice hm (by decide) hB.defSet hnon
  obtain ⟨f,hdef,hsel⟩ := hf
  obtain ⟨V,hV,hc⟩ := Unary.regular_base_map (by decide : 0 < 2) hB.op hB.defSet hdef
  refine ⟨V,hV.sub.trans interior_subset,hV.op,hV.defSet,(hB.trans hV).exceptional,f,?_,
    hc.continuousOn,fun x hx ↦ hsel x (hV.sub hx)⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact RankAux.point_def S V f
  · exact S.defMap_subset hm (by decide) hdef hV.defSet hV.sub

#print axioms bad_iff_sup
#print axioms upper_nonempty
#print axioms smooth_upper_pair
end DefinableGradient.Barrier
