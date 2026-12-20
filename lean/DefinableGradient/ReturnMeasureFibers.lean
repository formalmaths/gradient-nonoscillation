module

public import DefinableGradient.ReturnMeasureArea

/-! # The two area bounds for the fibers of the energy map -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace DefinableGradient.Return.Central

variable {𝓢 : OMinimal} {n N : ℕ+} {ρ γ α β : ℝ} {I J D S h M DE DR B}
  (H : CentralData 𝓢 n N ρ γ α β I J D S h M DE DR B)

include H

/-- Lemma 6.3 (nri:centralmeasure, eq:return-multiplicities).
The energy sections of the open domain are open and carry the C¹ slices. -/
theorem energy_slice {R : ℝ} (hR : R ∈ I) :
    IsOpen (DE R) ∧ ContDiffOn ℝ 1 (fun E ↦ S (R,E)) (DE R) := by
  rw [H.energyFiber R hR]
  have ho : IsOpen J := H.energies.symm ▸ isOpen_Ioo
  exact ⟨ho.inter (H.openD.preimage (continuous_const.prodMk continuous_id)),
    H.regular.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ ht ↦ ht.2)⟩

/-- Lemma 6.3 (nri:centralmeasure, eq:return-multiplicities).
The energy derivative is positive, so its area is its integral. -/
theorem energy_area {R : ℝ} (hR : R ∈ I) :
    ∫⁻ E in DE R, ENNReal.ofReal (energy S R E) ≤ n.val * ENNReal.ofReal ρ := by
  obtain ⟨ho,hf⟩ := energy_slice H hR
  have hd (E) (hE : E ∈ DE R) : (R,E) ∈ D := by
    rw [H.energyFiber R hR] at hE
    exact hE.2
  have hE : (α+β)/2 ∈ J := by
    rw [H.energies]
    constructor <;> linarith [H.endpoints]
  have hρ : volume (Ioo 0 ρ) = ENNReal.ofReal ρ := by rw [Real.volume_Ioo,sub_zero]
  rw [← hρ]
  refine le_trans (le_of_eq ?_) (area_formula ho hf (fun E ht ↦ H.range (hd E ht)) ?_)
  · apply setLIntegral_congr_fun ho.measurableSet
    intro E ht
    have hp : 0 < energy S R E := H.increasing _ (hd E ht)
    exact congrArg ENNReal.ofReal (abs_of_pos hp).symm
  intro s hs
  refine le_trans (encard_mono ?_) (H.counts R hR _ hE s hs).1
  exact fun _ h ↦ ⟨h.1,h.2.1⟩

/-- Lemma 6.3 (nri:centralmeasure, eq:return-multiplicities).
For each fixed energy, the second multiplicity counts precisely the
noncritical radial preimages needed for the absolute derivative integral. -/
theorem radial_area {E : ℝ} (hE : E ∈ J) :
    ∫⁻ R in DR E, ENNReal.ofReal |radial S R E| ≤ N.val * ENNReal.ofReal ρ := by
  rw [H.radialFiber E hE]
  have hi : IsOpen I := H.radii.symm ▸ isOpen_Ioo
  have ho : IsOpen {R ∈ I | (R,E) ∈ D} :=
    hi.inter (H.openD.preimage (continuous_id.prodMk continuous_const))
  have hf : ContDiffOn ℝ 1 (fun R ↦ S (R,E)) {R ∈ I | (R,E) ∈ D} :=
    H.regular.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ ht ↦ ht.2)
  have hρ : volume (Ioo 0 ρ) = ENNReal.ofReal ρ := by rw [Real.volume_Ioo,sub_zero]
  rw [← hρ]
  refine area_formula ho hf (fun _ ht ↦ H.range ht.2) fun s hs ↦ ?_
  have hr : (3/4 : ℝ) ∈ I := by rw [H.radii]; constructor <;> norm_num
  rw [← H.radialFiber E hE]
  exact (H.counts _ hr E hE s hs).2

#print axioms energy_slice
#print axioms energy_area
#print axioms radial_area

end DefinableGradient.Return.Central
