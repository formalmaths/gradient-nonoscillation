module

public import DefinableGradient.InverseCoordinates
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Smoothness of the selected inverse branch in Lemma 2.45 -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator

namespace DefinableGradient.NormalChart
open Formula OMinimal

variable {𝓢 : OMinimal} {m : ℕ} {p k : ℕ+} {H : ℝ}
  {δ : Point m → ℝ} {U : Set (Point m)} {h : Point m → Point k}
  {N : Point m → Matrix (Fin (m + k.val)) (Fin k) ℝ}
  {P : Point m → Point (m + k.val)} {S : Point m → Mat (m + k.val)}
  {Φ : Point m × Point k → Point (m + k.val)}
  {V : Set (Point (m + k.val))} {Y : Point (m + k.val) → Point m × Point k}

/-- Lemma 2.45 (eq:chart:branch), the local inverse function theorem in equal
dimensions at a point where the derivative has trivial kernel. -/
theorem chart_local_inverse {d : ℕ} {F : Point d → Point d} {z : Point d}
    (hc : ContDiffAt ℝ p.val F z) (hi : Function.Injective (fderiv ℝ F z)) :
    ∃ L : Point d → Point d, ContDiffAt ℝ p.val L (F z) ∧ L (F z) = z ∧
      ∀ᶠ y in 𝓝 (F z), F (L y) = y := by
  have hp : (p.val : WithTop ℕ∞) ≠ 0 := by exact_mod_cast p.pos.ne'
  let e := (LinearEquiv.ofInjectiveOfFinrankEq
    (fderiv ℝ F z).toLinearMap hi rfl).toContinuousLinearEquiv
  have hd : HasFDerivAt F e.toContinuousLinearMap z :=
    (hc.differentiableAt hp).hasFDerivAt
  exact ⟨hc.localInverse hd hp, hc.to_localInverse hd hp, hc.localInverse_apply_image hd hp,
    (hc.hasStrictFDerivAt hd hp).eventually_right_inverse⟩

/-- Lemma 2.45 (nri:s2:inverse), near each point of V the local inverse
remains in the strict branch ball. Uniqueness there identifies it with Y. -/
theorem ChartBounds.inverse_regular (hb : ChartBounds 𝓢 m p k H δ U h N P S Φ)
    (hδ : ∀ u v, |δ u - δ v| ≤ ‖u - v‖) (hU : U = {u | 0 < δ u})
    (a : ℝ) (hV : V ⊆ Set.image2 concatenate U univ)
    (hY : ∀ u ∈ U, ∀ y : Point k, concatenate u y ∈ V → ∀ q : Point m × Point k,
      Y (concatenate u y) = q ↔ q.1 ∈ U ∧ ‖joint q - concatenate u (0 : Point k)‖ < a * δ u ∧
        Φ q = concatenate u y)
    (hi : ∀ z ∈ V, Function.Injective (fderiv ℝ (Φ ∘ unpack m k.val) (joint (Y z)))) :
    ContDiffOn ℝ p.val Y V := by
  let B := fstCoord m k.val
  let c := fun z ↦ concatenate (B z) (0 : Point k)
  have hbranch (z) (hz : z ∈ V) (q : Point m × Point k) :
      Y z = q ↔ q.1 ∈ U ∧ ‖joint q - c z‖ < a * δ (B z) ∧ Φ q = z := by
    obtain ⟨u, hu, v, _, rfl⟩ := hV hz
    simpa only [c, B, fstCoord_concat] using hY u hu v hz q
  have ho := open_U hδ hU
  have hB : Continuous B := (unpack m k.val).continuous.fst
  have hcenter : Continuous c :=
    (unpack m k.val).symm.continuous.comp (hB.prodMk continuous_const)
  have hrad : Continuous (fun z ↦ a * δ (B z)) := ((continuous_delta hδ).comp hB).const_mul a
  intro z hz
  obtain ⟨hu, hball, hright⟩ := (hbranch z hz (Y z)).mp rfl
  let F := Φ ∘ unpack m k.val
  have he : unpack m k.val (joint (Y z)) = Y z :=
    (unpack m k.val).apply_symm_apply (Y z)
  have hF : F (joint (Y z)) = z := by
    simp only [F, Function.comp_apply, he, hright]
  have hc : ContDiffAt ℝ p.val F (joint (Y z)) := by
    apply ContDiffAt.comp _ _ (unpack m k.val).contDiff.contDiffAt
    rw [he]
    exact hb.regular_chart.contDiffAt ((ho.prod isOpen_univ).mem_nhds ⟨hu, trivial⟩)
  obtain ⟨L, hL, hLz, hright'⟩ := chart_local_inverse (p := p) hc (hi z hz)
  rw [hF] at hL hLz hright'
  let Z := unpack m k.val ∘ L
  have hZ : ContDiffAt ℝ p.val Z z := (unpack m k.val).contDiff.contDiffAt.comp z hL
  have hZz : Z z = Y z := by simp only [Z, Function.comp_apply, hLz, he]
  have hbase : ∀ᶠ y in 𝓝 z, (Z y).1 ∈ U :=
    hZ.continuousAt.fst.preimage_mem_nhds (ho.mem_nhds (by rw [hZz]; exact hu))
  have hclose : ∀ᶠ y in 𝓝 z, ‖L y - c y‖ < a * δ (B y) :=
    (hL.continuousAt.sub hcenter.continuousAt).norm.eventually_lt hrad.continuousAt
      (by rw [Pi.sub_apply, hLz]; exact hball)
  refine hZ.contDiffWithinAt.congr_of_eventuallyEq ?_ hZz.symm
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hbase,
    mem_nhdsWithin_of_mem_nhds hclose, mem_nhdsWithin_of_mem_nhds hright'] with y hy hb hc hr
  apply (hbranch y hy (Z y)).mpr
  refine ⟨hb, ?_, hr⟩
  have hj : joint (Z y) = L y := (unpack m k.val).symm_apply_apply (L y)
  rwa [hj]

#print axioms chart_local_inverse
#print axioms ChartBounds.inverse_regular

end DefinableGradient.NormalChart
