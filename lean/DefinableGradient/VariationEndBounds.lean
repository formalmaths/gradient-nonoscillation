module

public import DefinableGradient.ObservationOriginal
public import DefinableGradient.ClockCases

public import Mathlib.Topology.Order.MonotoneConvergence

/-! # Corollary 8.5 (nri:variation), monotone convergence and the exact 2q bound -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Observations
open Formula OMinimal Minimum Blocks

variable {q : ℕ} {g : ℝ → Point q} {O : Set ℝ} {a b B : ℝ}

/-- Corollary 8.5(ii) (nri:variation, eq:obs-bounded).
Apply real monotone convergence on the right tail to every signed
coordinate and undo the signs. The finite product limit is the required
Euclidean limit, also when the right endpoint is infinite. -/
theorem variation_limit (ho : IsOpen O) (hb : b ∈ O)
    (hB : ∀ r ∈ O ∩ Ioi b, ‖g r‖ ≤ B) (hs : SignedMonotone g (O ∩ Ioi b)) :
    ∃ w : Point q, EndZero O (fun r ↦ ‖g r - w‖) := by
  let K := O ∩ Ioi b
  obtain ⟨t,ht,hbt⟩ := Clock.later ho hb
  let inst : Nonempty K := ⟨⟨t,ht,hbt⟩⟩
  obtain ⟨σ,hσ,hm⟩ := hs
  let u := fun i (r : K) ↦ σ i * g r i
  let l := fun i ↦ ⨆ r, u i r
  have hc (i) : Tendsto (u i) atTop (𝓝 (l i)) := by
    apply tendsto_atTop_ciSup (f := u i)
      (fun r s hrs ↦ hm i r.property s.property hrs)
    refine ⟨B,?_⟩
    rintro _ ⟨r,rfl⟩
    apply (le_abs_self _).trans
    have h := (PiLp.norm_apply_le (g r) i).trans (hB _ r.property)
    rcases hσ i with h' | h' <;> simpa [u,h',Real.norm_eq_abs] using h
  let w : Point q := WithLp.toLp 2 (fun i ↦ σ i * l i)
  have hcoord (i) : Tendsto (fun r : K ↦ g r i) atTop (𝓝 (w i)) := by
    have h := (hc i).const_mul (σ i)
    change Tendsto _ _ (𝓝 (σ i * l i))
    rcases hσ i with h' | h' <;> simpa [u,h'] using h
  have hprod : Tendsto (fun r : K ↦ (g r).ofLp) atTop (𝓝 w.ofLp) :=
    tendsto_pi_nhds.mpr hcoord
  have hlim : Tendsto (fun r : K ↦ g r) atTop (𝓝 w) :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin q ↦ ℝ)).tendsto w.ofLp).comp hprod
  refine ⟨w,?_⟩
  intro δ hδ
  obtain ⟨c,hc'⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim δ hδ)
  refine ⟨c,c.property.1,?_⟩
  rintro r ⟨hr,hcr⟩
  change ‖g r - w‖ < δ
  rw [← dist_eq_norm]
  exact hc' ⟨r,hr,lt_trans c.property.2 hcr⟩ (le_of_lt hcr)

#print axioms variation_limit

/-- Corollary 8.5(ii) (nri:variation, eq:obs-bounded).
On a single convex tail every sample step is internal. Bound lengths by
coordinate increments and telescope each signed coordinate as in 8.4. -/
theorem variation_bound_end (hc : Convex ℝ O) (hab : a < b) (hb : b ∈ O)
    (hbdd : BddAbove ((fun t ↦ ‖g t‖) '' (O ∩ Ioi a)))
    (hs : SignedMonotone g (O ∩ Ioi b)) :
    totalVariation (O ∩ Ioi b) g ≤ ((2 * q * peak g (O ∩ Ioi a) : ℝ) : EReal) := by
  let K := O ∩ Ioi b
  let B := peak g (O ∩ Ioi a)
  have hbound (r) (hr : r ∈ O ∩ Ioi a) : ‖g r‖ ≤ B :=
    le_csSup hbdd (mem_image_of_mem _ hr)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hbound b ⟨hb,hab⟩)
  have hu (r) (hr : r ∈ K) : ‖g r‖ ≤ B := hbound r ⟨hr.1,hab.trans hr.2⟩
  apply sSup_le
  rintro v (rfl | ⟨m,t,ht,hle,rfl⟩)
  · exact_mod_cast (show 0 ≤ 2 * q * B by positivity)
  · apply EReal.coe_le_coe
    have hm : Pieces.inside m.val t K = Finset.range m.val := by
      let inst' : DecidablePred (· ∈ K) := fun _ ↦ Classical.propDecidable _
      ext i
      exact ⟨fun hi ↦ (Finset.mem_filter.mp hi).1,fun hi ↦
        Finset.mem_filter.mpr ⟨hi,ht i (Finset.mem_range.mp hi).le,ht _ (Finset.mem_range.mp hi)⟩⟩
    have h := Pieces.inside_estimate hB hu (hc.inter (convex_Ioi _)) hs hle
    rw [hm] at h
    exact h.1.trans h.2

#print axioms variation_bound_end

end DefinableGradient.Observations
