module

public import DefinableGradient.ReturnDiskOneBand
public import DefinableGradient.ReturnDiskRange

/-! # Work and radial derivatives on the unit disk -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Return
open Matrix OMinimal Formula Minimum NormalChart Time Levels Choice EnergyBands

open DiskWork
open Visits.DiskWork
set_option maxHeartbeats 3200000 in
-- The comparison specializes all dependent dimensions and the full selected level profile.
/-- Lemma 6.5 (lem:return-work). Work and radial derivatives on the unit disk. -/
theorem return_work_original : ReturnWorkStatement := by
  intro C hunit hp q κ γ hk hγ W hw ho Z hc hb hd O hO hop hdO L _hL _hdL u B hpay rangeOn
  obtain ⟨U, hU, hu, hs, p, K, ψ, hK, _, hψ, hbψ, hdψ, hrows⟩ :=
    joint_rows C hw ho hc hb hd hO hop hk hpay
  have hf : ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ V ∈ C.family, V ⊆ U ∧ ∀ y ∈ V,
    ∀ z ∈ C.Sdisk, (y, z) ∈ C.𝓞 →
      max ‖(pulled C (y, z)).1 +
        toEuclideanLin (C.G y)⁻¹ (gradient (fun u ↦ C.H (u, z)) y)‖
        ‖C.a y • (pulled C (y, z)).2 + vertical C (y, z)‖ ≤
      ε * ‖vertical C (y, z)‖ + K * C.a y * ‖fderiv ℝ ψ y (pulled C (y, z)).1‖ := by
    intro ε hε
    obtain ⟨V, hV, hvu, hv⟩ := hrows ε hε
    exact ⟨V, hV, hvu, fun y hy ↦ (hv y hy).1⟩
  let A := disk_comparison C hU hu hs hK hψ hbψ hdψ hf
  have hdiam : Metric.diam A.K = 2 := disk_diam C hunit
  have hM : 1 + 2 * (A.k.val : ℝ) = 1 + A.k.val * Metric.diam A.K := by
    rw [hdiam, mul_comm]
  obtain ⟨V, hV, hvo, n, l, r, s, R, hR, j, J, w, e, v, f, d, hj, hbj, hdj, hJ, hbJ, hdJ, hwc, hwb,
    hsmall, hinfo, hlabel, hmono, hdense, hrange, hsel, hspeed, hstack, hunif,
    _, _, _, hcost, hup⟩ :=
    work_order_original A _ hM
  have hvu : V ⊆ U := hV.2
  have hvw := hvu.trans hs
  let μ := reserveValue A j
  have hμ := reserve_def A hV hvo hj hdj
  have he i := (hinfo i).1
  have hde i := (hinfo i).2.1
  have hden i := (hinfo i).2.2.2.2.2.1
  have hl i y hy t ht := (hlabel i y hy t ht).1
  have hpos i y hy t ht := (hlabel i y hy t ht).2.1
  have hsp (i) (y) (hy : y ∈ V) (t) (ht : t ∈ Ioo (0 : ℝ) 1) :
      deriv (fun x ↦ e i (y, x)) t = A.a y * f i (y, t) * μ (y, e i (y, t)) :=
    hspeed i y hy t ht _ rfl
  choose σ hdσ hσ hmσ hsel' using hsel
  obtain ⟨X, hX, _, hxv, D, hD⟩ := chain_domains A hV hvo he hde hl hpos
    (fun i y hy t ht ↦ (hsel' i y hy t ht).1)
  let k := workDensity A μ e D
  have hsd i := (hD i).1
  have hdd i := (hD i).2.2.1
  have hkd := workDensity_def A hV hμ hsd hdd hl hde
  obtain ⟨hn, hint⟩ := density_integral A (h := k) hxv he
    (fun i ↦ (hinfo i).2.2.2.1) hden hlabel hmono hdense hrange hsp hstack
    hsd (fun i ↦ (hD i).2.2.2.1) (fun _ _ ↦ rfl)
  obtain ⟨G, hG, hgo, hgx, hgrid⟩ := work_grid A C.𝓞 (fun _ h ↦ h.1) (energy_bound C)
    hV hvo hX hxv hinfo hlabel hmono hrange hstack hunif
  have hgv := hgx.trans hxv
  have hgw : G ⊆ C.W := hgv.trans hvw
  have hgv' : G ×ˢ (univ : Set ℝ) ⊆ V ×ˢ univ := prod_mono_left hgv
  refine ⟨G, hG.1, hgo, w, k, hwb.subset (image_mono hgv'), hwc.mono hgv',
    density_restrict C hG.1 hgv hkd, fun y hy ↦ hn y (hgv hy), hgw, ?_, hgrid, ?_, ?_⟩
  · intro y hy a b hab
    obtain ⟨h₁, h₂, h₃⟩ := hint y (hgx hy) a b hab
    refine ⟨h₁, h₂.subset ?_, h₃⟩
    intro t ht
    exact ⟨(range_mem C hU hu hs (hvu (hgv hy)) t hunit).mpr ht.1.2, ht.2⟩
  · apply debit C hp (zero_lt_one.trans_le hR) hG.1 hgo hgw hgv hJ hbJ hdJ
    apply transfer_inequalities C hvu hvo hJ hcost
    intro ε hε
    obtain ⟨T, hT, ht, ht'⟩ := hup ε hε
    exact ⟨T, hT.1, ht, ht'⟩
  intro ρ hρ F T hF hdF hFp
  have hO' : O ⊆ C.U ×ˢ Ioi (0 : ℝ) := fun _ h ↦ ⟨hw.1 (hO h).1, (hO h).2⟩
  let P := fun (i : Fin r) (y : Point C.m) ↦
    ∀ R ∈ Icc (1/2 : ℝ) 1, ∀ Y ∈ B, ∀ s ∈ Ioo 0 ρ,
        Y = C.ζ (y, R) → ∀ v, (y, v) ∈ D i → F (Y, s) = e i (y, v) →
        1 ≤ γ * (C.a y * μ (y, e i (y, v)))⁻¹ * deriv (fun r ↦ F (Y, r)) s →
        |fderiv ℝ (fun w ↦ F (w, s)) Y (deriv (fun r ↦ C.ζ (y, r)) R)| ≤
          γ * deriv (fun r ↦ F (Y, r)) s →
        Y.2 * ‖toEuclideanLin (L Y) (liftedField C.g F Y s)‖ ≤
          3 * κ * γ * deriv (fun r ↦ F (Y, r)) s
  have hper (i : Fin r) : ∃ M ∈ C.family, ∀ y ∈ M, P i y := by
    obtain ⟨hq, hA, hr⟩ := label_graphs A (hsd i) (hdd i) (hde i) (hl i) hμ
    have hσb := A.compact.2.1.isBounded.subset (hmσ i).image_subset
    obtain ⟨M, hM', _, hm⟩ := one_band C (ψ := ψ) (L := L) hV.1 hvw hO' hop
      (fun ε hε ↦ by
        obtain ⟨T, hT, ht, h⟩ := hsmall ε hε
        exact ⟨T, hT.1, ht, h⟩)
      (fun ε hε ↦ by
        obtain ⟨T, hT, _, h⟩ := hrows ε hε
        exact ⟨T, hT, fun y hy ↦ (h y hy).2⟩)
      hunit hvo hdO (hψ.mono hvu) (hbψ.subset (image_mono hvu))
      (C.S.defMap_subset C.positiveDim p.pos hdψ hV.1.2.1 hvu)
      hj hbj hdj hγ hk hK hF hρ hdF hFp (hsd i) (hD i).2.1 (hdd i)
      (he i) (hde i) (hσ i) (hdσ i) hσb hq hA hr (by
        intro y t hyt
        obtain ⟨hy, ht⟩ := hsd i hyt
        have hs' := hsp i y hy t ht
        have ha := A.width.2.1 _ (hvu hy)
        have hm := reserve_pos A (j := j) (y := y) (E := e i (y, t)) (hpos i y hy t ht) hs'
        refine ⟨hm, Real.sq_sqrt (by positivity), ((hD i).2.2.2.2 y t hyt).2.2, ?_,
          hpos i y hy t ht, ?_⟩
        · have h := (hsel' i y hy t ht).2.2
          rw [hdiam, mul_comm] at h
          exact h
        · refine hs'.le.trans ?_
          rw [mul_comm (A.a y)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ((hden i).2.1 ⟨hy, ht⟩).2 ha.le) hm.le)
    exact ⟨M, hM', hm⟩
  obtain ⟨M, hM', hall⟩ := C.toWidth.common hper
  refine ⟨G ∩ M, C.toWidth.complete_family.inter_mem hG.1 hM', inter_subset_left, ?_⟩
  intro y hy R hr Y hY t ht hY' hmass hrad
  have hk' : 0 < k (y, F (Y, t)) := by
    by_contra! hbad
    have hzero := le_antisymm hbad (hn y (hgv hy.1) _)
    erw [hzero, mul_zero, zero_mul] at hmass
    exact (not_le.mpr zero_lt_one) hmass
  obtain ⟨i, a, ha, heq, hval⟩ := workDensity_pos A hk'
  refine hall y hy.2 i R hr Y hY t ht hY' a ha heq ?_ hrad
  have heq' : k (y, F (Y, t)) = (C.a y * μ (y, e i (y, a)))⁻¹ :=
    hval.trans (congrArg (fun b ↦ (C.a y * μ (y, b))⁻¹) heq)
  exact hmass.trans_eq (congrArg (fun x ↦ γ * x * deriv (fun r ↦ F (Y, r)) t) heq')

#print ReturnWorkStatement
#check @return_work_original
#print axioms return_work_original

end DefinableGradient.Return
