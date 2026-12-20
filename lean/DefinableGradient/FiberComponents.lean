module

public import DefinableGradient.FiberCoordinateCollar
public import DefinableGradient.FiberSlice

/-! # The derivative comparisons on a fixed vertical fiber -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Unary
open OMinimal

/-- Lemma 2.53 (nri:s2:diff), after finding the collar, the original
limit along S_z gives the limit of each coordinate difference on (0,λ(z)). -/
theorem difference_zero {m k : ℕ} {f : Point (m + 1) → Point k} {h : Point m → Point k}
    {x : Point m} {T : Set ℝ} {b : ℝ} (hb : 0 < b) (hT : Ioo 0 b ⊆ T)
    (hl : Tendsto (fun s ↦ f (concatenate x (singletonCoord s))) (𝓝[T] 0) (𝓝 (h x)))
    (i : Fin k) :
    Tendsto (fun s ↦ coordDiff f h i (concatenate x (singletonCoord s))) (𝓝[>] 0) (𝓝 0) := by
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[T] 0 :=
    nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hb) hT)
  have hc := ((PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i).tendsto (h x)).comp
    (hl.mono_left hle)
  simpa only [coordDiff,fstCoord_concat,sub_self,Function.comp_apply] using (hc.sub_const (h x i))

/-- Lemma 2.53 (nri:s2:diff). On the fixed collar
apply the mean value theorem and monotonicity to the scaled vertical
derivative of the coordinate difference. -/
theorem radial_component {S : OMinimal} {m : ℕ} {Q : Set (Point (m + 1))}
    {g d : Point (m + 1) → ℝ} {x : Point m} {b : ℝ} (hb : 0 < b)
    (hQ : ∀ s ∈ Ioo 0 b, concatenate x (singletonCoord s) ∈ Q)
    (hd : S.DefScalar Q d)
    (hc : ContDiffOn ℝ 1 (fun s ↦ g (concatenate x (singletonCoord s))) (Ioo 0 b))
    (hl : Tendsto (fun s ↦ g (concatenate x (singletonCoord s))) (𝓝[>] 0) (𝓝 0))
    (he : ∀ s ∈ Ioo 0 b, d (concatenate x (singletonCoord s)) =
      deriv (fun t ↦ g (concatenate x (singletonCoord t))) s) :
    Tendsto (fun s : ℝ ↦ s * |deriv (fun t ↦ g (concatenate x (singletonCoord t))) s|)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨F,hF,hg⟩ := slice_germ hd x hb hQ
  apply radial_limit (S := S) (F := fun t ↦ t * |F t|) hb hc hl (weighted_germ hF)
  filter_upwards [hg,Ioo_mem_nhdsGT hb] with s hs hs' using
    congrArg (fun t : ℝ ↦ s * |t|) (hs.trans (he s hs'))

#print axioms difference_zero
#print axioms radial_component
end DefinableGradient.Unary
