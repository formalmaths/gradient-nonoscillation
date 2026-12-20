module

public import DefinableGradient.ReturnExclusionExcursion
public import DefinableGradient.ReturnExclusionRootWorkCovered
public import DefinableGradient.ReturnExclusionCentral
public import DefinableGradient.ReturnExclusionWitnessApply
public import DefinableGradient.ReturnExclusionRegularChoice
public import DefinableGradient.ReturnExclusionCompareOriginal
public import DefinableGradient.ReturnExclusionRootIndependent
public import DefinableGradient.ReturnExclusionRegularSet

/-! # Exclusion of access by the two visits and the sign obstruction -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions
open Bands Levels.Choice Levels.EnergyBands

open Return WidthVisits

set_option maxHeartbeats 5200000 in
-- Keep the same dependent indices through the counts, sections, work and comparison.
/-- Proposition 6.8 (prop:return). Exclude access in the cap model of the field. -/
theorem cap_exclusion (D : CapData) : D.C.accessed = ∅ := by
  classical
  by_contra hne
  obtain ⟨k, M, hk, hM, O₀, hO₀, ho₀, hs₀, W₀, hW₀, hw₀, hm, herror⟩ := field_error D.C D.L
  obtain ⟨n, S, f, hS, N, hN, ρ, hρ, T, htf, htn, hts, htr, hr₁, hr₂, hcover, A, hA, ha, hA₀,
    hν, j, l, F, I, hatlas⟩ := finite_atlas D (k := k) hM hO₀ ho₀ hs₀
  let : Fintype T := htf.fintype
  let ι := Σ ν : T, Fin (j ν)
  let p := fun i : ι ↦ i.1.val
  let J := fun i : ι ↦ F i.1 i.2
  have hr (i : ι) : (p i).2 = ρ := htr _ i.1.property
  have hb (i : ι) : Nonempty (BandData D f (hν i.1) A (J i)) := by
    obtain ⟨_, _, _, _, _, h, _⟩ := hatlas i.1
    exact h i.2
  let B := fun i : ι ↦ Classical.choice (hb i)
  obtain ⟨W, hW, hw, hWA, K, α, hK, hα, hgf, hgraphs, hbnd, P, hP, hpo, hPW, hdec,
    q, g, hg, hz, hctrl⟩ :=
    observations D (ι := ι) (p := p) (G := J) (hν := fun i ↦ hν i.1) B
      (k := k) hM hr hA ha
  obtain ⟨U₀, hU₀, ht₀, hvar⟩ := variation D.C D.L hP hρ.1
  obtain ⟨a, hacc, U₁, h₁, U, hU, ho, hc, hs, hcut, hrec, W₂, hW₂, hw₂, h₂u, O, E, R, Z,
    hOP, hO₂, hop, hdO, hpair, hzc, hzb, hzd, hR, hdR, hRE, hdet, hbound, hpay, hsharp, hrow⟩ :=
    final_region D.C D.L hM hW₀ hw₀ hm hU₀ hP hpo hg
  have hOA := (hOP.trans hPW).trans hWA
  have hOU : O ⊆ Lift.cylinder U (Ioi 0) := fun _ h ↦ ⟨h₂u (hO₂ h).1, (hO₂ h).2⟩
  have hband := work_bands D (p := p) (G := J) (hν := fun i ↦ hν i.1) B hr hdO hOA
  obtain ⟨disk, hdisk, hunit, hball, hrot, hθ, hθd⟩ := unit_visits (workWidth D.C hacc hU ho hc)
  let X := unitVisits disk hdisk
  obtain ⟨hγ, _, hsmall⟩ := gamma_bounds D.C k
  obtain ⟨W₄, h₄, hw₄, Y, hY, hy₄, h₄₃, U₂, h₂, hwork, w, d, r, c, H, hwb, hwc, hdd,
    hdn, hfinite, hint, hnn, htoll, hgrid, hrows⟩ :=
    work_at D.C hacc hU ho hc disk hdisk D.L
      (q := ⟨_, Nat.mul_pos (Nat.succ_pos D.C.m) (Nat.succ_pos (D.C.m + 1))⟩)
      (Z := Z) (F := J) (L := R) (O := O)
      (factor_bounds D.C hM).1 hγ hρ.1 hsmall
      hW₂ h₂u hw₂ hzc hzb hzd hO₂ (hOP.trans hP.1) hop hdO hR hdR hpay hband
  obtain ⟨G, hG, hsub, hL, hradius, E₁, E₂, he₁, he₂, hd₁, hd₂, hgap, hret, ν, hcap, hfixed⟩ :=
    work_cap D hacc hU ho hc disk hdisk hvar htf htn htr hcover h₁ hs hcut hrec h₄ hw₄
      h₂ hwork hwb hwc hdn hint htoll hgrid
  let η : T := ⟨ν, hcap⟩
  have hν' := hts hcap
  have hρ' := htr ν hcap
  obtain ⟨V, hV, hvo, hAV, hj, _, hI, hbands, hinv, he, hark⟩ := hatlas η
  have hPA := hPW.trans hWA
  have hPV := hPA.trans hAV
  have hcomp := component_trace D (ν := ν) hP hPV hI he hark
  have hgu := hsub.trans (inter_subset_left.trans hs)
  obtain ⟨i, W₅, h₅, ho₅, h₅₄, hcov, hatt, hy, hY', hζ, hπ, hroot⟩ :=
    work_covered D hacc hU ho hc disk hdisk hball hrot hθ hθd hν' hP hpo h₄ hw₄ h₄₃
      hcomp he₁ he₂ hd₁ hd₂ (fun x hx ↦ (hgap x hx).1) ht₀ hfixed hgu hL hradius
  have hFP := work_bands D (p := p) (G := J) (hν := fun i ↦ hν i.1) B hr hP.2.1 hPA
  rw [← hρ'] at hFP hband hrows hr₁ hr₂
  obtain ⟨hnum, _, hma, W₆, h₆, ho₆, h₆y, hda, hmiddle⟩ :=
    central_middle D hacc hU ho hc disk hdisk (n := n) (N := N) (q := S)
      (F := F η) (k := d) (b := threshold D.C k) (κ := kappa D.C) (L := R)
      h₅ h₅₄ hν' hγ.1 hj hr₁ hP hpo hatt hy hY' hζ hπ hroot
      (fun i ↦ ⟨(hFP ⟨η, i⟩).1, (hFP ⟨η, i⟩).2.1⟩) (fun y hy ↦ hbands y (hPV hy))
      (fun i y hy ↦ hinv i y (hPV hy)) (fun ν hv ↦ (hN ν hv).1) hdd hdn
      (fun x hx ↦ (hfinite x hx).1) hd₁ hd₂ hgap hY hOP
      (fun x hx r hr y hy i ↦ hrows x hx r hr y hy ⟨η, i⟩)
  obtain ⟨_, _, hτ, hl⟩ := stability_positive D.C k hM
  obtain ⟨hdb, W₇, h₇, ho₇, h₇₂, hmb⟩ :=
    regular_set D (n := n) (N := N) (S := S) (F := F η) (ν := ν)
      (hN ν hν').2 hν' hnum hj ⟨(threshold_mem D.C k).1, (threshold_mem D.C k).2.le⟩
      hτ hl hr₂ hacc hU ho hc hW₂ hw₂ h₂u (hOP.trans hP.1) hdO hop hOU hpair hR hdR hRE
      (fun i ↦ ⟨(hband ⟨η, i⟩).1, (hband ⟨η, i⟩).2.1⟩)
      (fun y hy ↦ (hbands y (hPV (hOP hy))).1) (fun i y hy ↦ hinv i y (hPV (hOP hy)))
  obtain ⟨_, _, hfam⟩ := work_family D.C hacc hU ho hc disk hdisk
  have h₇' : W₇ ∈ X.family := by rw [hfam]; exact ⟨h₇, h₇₂.trans h₂u⟩
  obtain ⟨W₈, h₈, ho₈, h₈₇, g', hmap, hg', hc', hv', hu', hθ'⟩ :=
    independent X.toAnchored hunit hrot h₆ h₇'
  have h₆₄ := h₆y.trans (inter_subset_left.trans h₅₄)
  have h₈₂ := h₈₇.trans h₇₂
  let EE : Fin 2 → Point D.C.m → ℝ := ![E₁, E₂]
  have hEE : ∀ i, D.C.S.DefScalar W₆ (EE i) := by
    intro i
    fin_cases i
    · exact D.C.S.defMap_subset X.positiveDim one_pos hd₁ h₆.2.1 h₆₄
    · exact D.C.S.defMap_subset X.positiveDim one_pos hd₂ h₆.2.1 h₆₄
  let ζ := fun x r ↦ Cap.pair (X.ζ (x, r))
  let bad₁ := fun x ↦ discardedRadii (radialInterior (F η) (ζ x) ν.2 (E₁ x) (E₂ x))
    (placedLabel (fun z ↦ S (ν, z)) (ζ x)) (fun e ↦ d (x, e)) (gamma D.C k) (E₁ x) (E₂ x)
  let bad₂ := Regular.bad a D.L.gbar (fun i ↦ workRow D.L.a D.L.gbar R (F η i))
    (threshold D.C k) (tolerance D.C k M) (slope D.C k M) ν.2
  obtain ⟨W₉, h₉, ho₉, h₉s, Δ, hΔ, hΔc, hΔd, hvol, hstay⟩ :=
    retained D (A := bad₁) (B := bad₂) (U := U) (𝓣 := X.family)
      (g := g') (E := EE) (a := a) (O := O)
      X.positiveDim X.toWidth.complete_family hν' h₆ ho₆ h₈ ho₈ X.width.2.2 hc X.width.2.1
      (fun _ hy ↦ (hOU hy).1) hop hdO hgf
      (fun G h ↦ D.C.S.defMap_subset (Nat.succ_pos _) one_pos (hgraphs G h).2 hdO (hOP.trans hPW))
      hEE hc' hv' hmap hu' hda (hdb W₈ h₈₂ h₈.2.1)
      (fun x hx ↦ ⟨fun _ h ↦ h.1, (hma x (h₆y hx).1).1.trans (hma x (h₆y hx).1).2.le⟩)
      (fun x hx ↦ ⟨fun _ h ↦ h.1, (hmb x (h₈₇ hx)).1.trans (hmb x (h₈₇ hx)).2.le⟩)
  have h₉₈ := h₉s.trans inter_subset_right
  obtain ⟨x, hx, v, hv, hc₉, havoid, hreg, t, htlt, htI, hyO, z, hz', hsigns⟩ :=
    witnesses_at D hacc hU ho hc disk hdisk (A := bad₁) (B := bad₂) (g := g') (E := EE) (ν := ν)
      h₉ h₉₈ hfixed (hL.trans inter_subset_left) hgu (ht₀.trans inter_subset_left) hρ.2 hvar
      hΔ hvol (fun x hx ↦ hpair x (h₈₂ hx)) (fun x hx v hv ↦ (hθ' x hx v hv).2)
      (hmap.mono_right (Set.prod_mono (h₆₄.trans h₄₃) Subset.rfl)) hstay
  let y := Lift.pair x (v * a x)
  have hq : Lift.Annulus.quotient a y = v := by
    have ha : a x ≠ 0 := (X.width.2.1 x (h₂u (h₈₂ (h₉₈ hx)))).ne'
    rw [Lift.Annulus.quotient, (Lift.Annulus.projections _ _).1, (Lift.Annulus.projections _ _).2]
    field_simp
  have hyB : y ∈ O ∩ Lift.Annulus.quotient a ⁻¹' Icc (3 / 5 : ℝ) (9 / 10) :=
    ⟨hyO, show Lift.Annulus.quotient a y ∈ _ from hq.symm ▸ hΔ hv⟩
  have hyζ : y = Cap.pair (X.ζ (g' (x, v))) :=
    (congrArg (@Cap.pair D.C.m) (hθ' x (h₉₈ hx) v (hΔ hv)).1).symm
  have hmid := hmiddle _ (h₉s hc₉).1 _ ⟨(hmap (show (x, v) ∈ _ from ⟨h₉₈ hx, hΔ hv⟩)).2, havoid⟩
    y hyB hyζ
  have hleft : D.L.f (y, z 0) < E₁ (g' (x, v)).1 := by
    have h := (hz' 0).2.2
    rw [show orientation 0 = 1 from ite_eq_left rfl, one_mul, sub_neg] at h
    exact h
  have hright : E₂ (g' (x, v)).1 < D.L.f (y, z 1) := by
    have h := (hz' 1).2.2
    rw [show orientation 1 = -1 from ite_eq_right (by decide), neg_one_mul, neg_lt_zero,
      sub_pos] at h
    exact h
  obtain ⟨i', r', hr', level, hlevel, h₀, h₁', hb', hreg'⟩ :=
    regular_height D (a := a) (R := R) (F := F η) (y := y) (v := v) (ξ := x)
      (hP.1 (hOP hyO)) rfl (hΔ hv) hreg hleft hright hmid
  let sections := groupSections D (p := p) (G := J) (hν := fun i ↦ hν i.1) B hW hw hWA hK hα
  let i₀ : ι := ⟨η, i'⟩
  obtain ⟨hu, hcontrol⟩ :=
    sharp D (p := p) (G := J) (hν := fun i ↦ hν i.1) B hW hw hWA hK hα
      (k := k) (j := g) (q := q) (R := R) hacc hU ho hc hOP hOU hsharp hctrl
  exact last_contradiction (sections i₀) (k := k) (M := M) (R := R)
    (u := Lift.Annulus.quotient a) (A := O ∩ Lift.Annulus.quotient a ⁻¹' Icc (3 / 5 : ℝ) (9 / 10))
    (z := z) (y := y) (s := t.1) (t := t.2) (r := r') (l := level) (𝒢 := ⋃ i, (sections i).graphs)
    hk hM hP hpo hPW (hdec i₀) hOP hop hu inter_subset_left (fun _ hy ↦ hy.2) hR hdet hbound
    (fun t ht htp ↦ herror t ht (hA₀ (hPA htp))) (hcontrol i₀) hrow
    (fun y hy ↦ hbnd i₀ y (hPW (hOP hy))) hyB hr' hlevel
    (fun i ↦ ⟨(hz' i).1, (hz' i).2.1⟩) h₀ h₁'
    (fun i ↦ (Finset.sup'_lt_iff Finset.univ_nonempty).mp hb' i (Finset.mem_univ _))
    hreg' htlt (fun _ h ↦ ⟨ht₀ (htI h).1, (htI h).2⟩)
    (fun _ h ↦ mem_iUnion.mpr ⟨i₀, h⟩) (fun i G h ↦ hsigns G h i)

/-- Proposition 6.8 (prop:return). In Setting 4.1 the polar field
excludes every accessed width. -/
theorem exclusion_original : ExclusionStatement :=
  fun C L ↦ cap_exclusion (model C L)

#print axioms cap_exclusion
#print axioms exclusion_original

end DefinableGradient.Polar.Exclusion
