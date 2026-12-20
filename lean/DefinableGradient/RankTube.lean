module

public import DefinableGradient.GraphChart
public import DefinableGradient.Quantifiers
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The open tube in Proposition 2.52

The inverse branch from Lemma 2.47 has invertible derivative by the
chain rule. The inverse function theorem makes its image open.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator

namespace DefinableGradient.NormalChart
open Formula Minimum OMinimal

variable {𝓢 : OMinimal} {m : ℕ} {p k : ℕ+} {H : ℝ}
  {δ : Point m → ℝ} {U : Set (Point m)} {h : Point m → Point k}
  {N : Point m → Matrix (Fin (m + k.val)) (Fin k) ℝ}
  {P : Point m → Point (m + k.val)} {S : Point m → Mat (m + k.val)}
  {Φ : Point m × Point k → Point (m + k.val)}
  {V : Set (Point (m + k.val))} {Y : Point (m + k.val) → Point m × Point k}

/-- Proposition 2.52 (nri:s2:blocks), smoothness of Θ on the full product. -/
theorem ChartBounds.regular_chart (hb : ChartBounds 𝓢 m p k H δ U h N P S Φ) :
    ContDiffOn ℝ p.val Φ (U ×ˢ univ) := by
  let A : Matrix (Fin (m + k.val)) (Fin k) ℝ →L[ℝ] (Point k →L[ℝ] Point (m + k.val)) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap
  have hm : MapsTo Prod.fst (U ×ˢ (univ : Set (Point k))) U := fun _ hz ↦ hz.1
  have hp : ContDiffOn ℝ p.val P U :=
    hb.regularP.of_le (by exact_mod_cast Nat.le_succ p.val)
  have hp' := hp.comp contDiff_fst.contDiffOn hm
  have hn := A.contDiff.comp_contDiffOn (hb.regularN.comp contDiff_fst.contDiffOn hm)
  exact (hp'.add (hn.clm_apply contDiff_snd.contDiffOn)).congr
    (fun z hz ↦ hb.chart z.1 hz.1 z.2)

/-- Proposition 2.52 (nri:s2:blocks), DΘ(Y(z)) DY(z) is the identity by
differentiating Θ ∘ Y on V. -/
theorem tube_differential (ho : IsOpen U)
    (hb : ChartBounds 𝓢 m p k H δ U h N P S Φ) (hv : IsOpen V)
    (hc : ContDiffOn ℝ p.val Y V) (hm : MapsTo Y V (U ×ˢ univ))
    (he : ∀ z ∈ V, Φ (Y z) = z) (z) (hz : z ∈ V) :
    (fderiv ℝ Φ (Y z)).comp (fderiv ℝ Y z) = ContinuousLinearMap.id ℝ _ := by
  have hp : (p.val : WithTop ℕ∞) ≠ 0 := by exact_mod_cast p.pos.ne'
  have hΦ := (hb.regular_chart.contDiffAt
    ((ho.prod isOpen_univ).mem_nhds (hm hz))).differentiableAt hp
  have hY := (hc.contDiffAt (hv.mem_nhds hz)).differentiableAt hp
  have hd := hΦ.hasFDerivAt.comp z hY.hasFDerivAt
  apply hd.unique
  apply (hasFDerivAt_id z).congr_of_eventuallyEq
  filter_upwards [hv.mem_nhds hz] with u hu using he u hu

/-- Proposition 2.52 (nri:s2:blocks), the derivative of Y is an isomorphism
between spaces of equal dimension, so Y(V) is open. -/
theorem tube_open (ho : IsOpen U) (hb : ChartBounds 𝓢 m p k H δ U h N P S Φ)
    (hv : IsOpen V) (hc : ContDiffOn ℝ p.val Y V) (hm : MapsTo Y V (U ×ˢ univ))
    (he : ∀ z ∈ V, Φ (Y z) = z) : IsOpen (Y '' V) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z, hz, rfl⟩
  have hdiff := tube_differential ho hb hv hc hm he z hz
  have hleft : Function.LeftInverse (fderiv ℝ Φ (Y z)) (fderiv ℝ Y z) := by
    intro w
    exact DFunLike.congr_fun hdiff w
  have hdim : Module.finrank ℝ (Point (m + k.val)) =
      Module.finrank ℝ (Point m × Point k) := by
    simp [Point, Module.finrank_prod]
  let e := (LinearEquiv.ofInjectiveOfFinrankEq
    (fderiv ℝ Y z).toLinearMap hleft.injective hdim).toContinuousLinearEquiv
  have hp : (p.val : WithTop ℕ∞) ≠ 0 := by exact_mod_cast p.pos.ne'
  have hs : HasStrictFDerivAt Y e.toContinuousLinearMap z :=
    (hc.contDiffAt (hv.mem_nhds hz)).hasStrictFDerivAt_fderiv hp
  rw [← hs.map_nhds_eq_of_equiv]
  exact Filter.image_mem_map (hv.mem_nhds hz)

#print axioms ChartBounds.regular_chart
#print axioms tube_differential
#print axioms tube_open


/-- Proposition 2.52 (nri:s2:blocks), the graph of Φ on Y(V) is the graph of
the branch Y with the two coordinate blocks exchanged. -/
theorem tube_graph (hy : 𝓢.DefMap V (joint ∘ Y)) (he : ∀ z ∈ V, Φ (Y z) = z) :
    𝓢.DefSet ((fun z ↦ concatenate (joint z) (Φ z)) '' (Y '' V)) := by
  let d := m + k.val
  have hd : 0 < d := Nat.add_pos_right m k.pos
  let G := (fun z ↦ concatenate (joint z) (Φ z)) '' (Y '' V)
  apply iff_test (Q := fun z ↦ z ∈ G)
    (Formula.graph hy (Nat.add_pos_left hd _) hd (second d d) (first d d))
  intro z
  constructor
  · rintro ⟨hz, heq⟩
    refine ⟨Y (last d d z), mem_image_of_mem Y hz, ?_⟩
    change concatenate ((joint ∘ Y) (last d d z)) (Φ (Y (last d d z))) = z
    rw [he _ hz, ← heq, split_coords]
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    simp only [he _ hu, last_concat, fstCoord_concat, Function.comp_apply, hu, and_self]

/-- Proposition 2.52 (nri:s2:blocks), the open definable tube and the restricted
chart with its two-sided inverse after Lemma 2.47. -/
theorem rank_tube (ho : IsOpen U) (hb : ChartBounds 𝓢 m p k H δ U h N P S Φ)
    (hv : IsOpen V) (hy : 𝓢.DefMap V (joint ∘ Y)) (hc : ContDiffOn ℝ p.val Y V)
    (hm : MapsTo Y V (U ×ˢ univ)) (he : ∀ z ∈ V, Φ (Y z) = z) :
    let T := Y '' V
    IsOpen T ∧ T ⊆ U ×ˢ univ ∧ 𝓢.DefSet (joint '' T) ∧
      𝓢.DefSet ((fun z ↦ concatenate (joint z) (Φ z)) '' T) ∧
      ContDiffOn ℝ p.val Φ T ∧ MapsTo Φ T V ∧ MapsTo Y V T ∧
      LeftInvOn Y Φ T ∧ RightInvOn Y Φ V := by
  have hg := tube_graph hy he
  have hd := 𝓢.project (n := m + k.val) (m := m + k.val) hg
  rw [image_image] at hd
  simp only [fstCoord_concat] at hd
  refine ⟨tube_open ho hb hv hc hm he, hm.image_subset, hd, hg,
    hb.regular_chart.mono hm.image_subset, ?_, mapsTo_image _ _, ?_, fun _ hz ↦ he _ hz⟩
  · rintro _ ⟨u, hu, rfl⟩
    rwa [he _ hu]
  · rintro _ ⟨u, hu, rfl⟩
    rw [he _ hu]

#print axioms tube_graph
#print axioms rank_tube

end DefinableGradient.NormalChart
