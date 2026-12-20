module

public import DefinableGradient.ChartInverseOriginal
public import DefinableGradient.TransferOriginalDirection
public import DefinableGradient.TransferOriginalEntries
public import DefinableGradient.TransferOriginalEstimates
public import DefinableGradient.TransferOriginalTests
public import DefinableGradient.TransferTube

/-! # The original proof of transfer to normal coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.NormalChart
open Time Formula Minimum OMinimal

/-- Lemma 2.47 (nri:s2:chart), including eq:chart:normalblock,
eq:chart:relative and eq:chart:normalize. Compile all thirteen conclusions
from the original chart branch, the scalar observations, the finite maximum
estimate and the invertible limiting normal block. -/
theorem chart_transfer_original : TransferStatement := by
  classical
  intro 𝓢 m p k H J 𝓓 ht U δ h N P S Φ ho hu hd hc x b w hb hx he htype hcl hw
  have hdef : 𝓢.DefScalar univ δ := (funext hd).symm ▸ TransferBase.cap_def hu
  have hδ : ∀ u v, |δ u - δ v| ≤ ‖u - v‖ := (funext hd).symm ▸ TransferBase.cap_lipschitz U
  have hU : U = {u | 0 < δ u} := (funext hd).symm ▸ TransferBase.cap_domain ho
  let a := (8 * H ^ 2)⁻¹
  let τ := (32 * H ^ 3)⁻¹
  let η := (8 * H ^ 2)⁻¹ * τ
  have hH := hc.bound
  have hp := zero_lt_one.trans_le hH
  have heq : τ = (4 * H)⁻¹ * a := by dsimp [a,τ]; field_simp; ring
  have hτ : 0 < τ := by unfold τ; positivity
  have hη : η ∈ Ioo (0 : ℝ) 1 := by
    have hhalf := (collar_constants hH (a := a) (τ := τ) (η := η) rfl heq rfl).2.2.1
    have hpos : 0 < η := by unfold η; positivity
    exact ⟨hpos, by nlinarith⟩
  let V := visitsTube U h δ τ
  obtain ⟨hv,hvd,hsub⟩ := hc.tube_data hdef hδ hU τ
  obtain ⟨Y,hY,hreg,hmp,hr,herr,hcol⟩ := chart_inverse_original 𝓢 m p k H δ U h N P S Φ hc
    hdef hδ hU a τ η rfl heq rfl V hsub rfl
  have hrange := capped_base_range ho hd
  have hratio := capped_ratio ht hrange hb (transfer_distance ht ho hu hd hb hcl hw).2.2.2
  have hsmall := cap_small_of_ratio ht hrange hratio
  let D := J ∩ x ⁻¹' V
  have hvis : D = (J ∩ b ⁻¹' U) ∩ {t ∈ J | ‖w t‖ < τ * δ (b t)} := hc.visits τ hx he
  have hD : D ∈ 𝓓 := by rw [hvis]; exact ht.inter hb (hsmall τ hτ)
  have hbase : D ⊆ J ∩ b ⁻¹' U := by rw [hvis]; exact inter_subset_left
  let B := fun t ↦ if t ∈ D then (Y (x t)).1 else 0
  let n := fun t ↦ if t ∈ D then (Y (x t)).2 else 0
  have hcoords (t : ℝ) (ht : t ∈ D) : (B t,n t) = Y (x t) := by simp [B,n,ht]
  have hest (t : ℝ) (hd : t ∈ D) :=
    herr (b t) (hbase hd).2 (w t) (x t) hd.2 (he t (hbase hd))
  have hcmp : ∀ t ∈ D, ‖concatenate (B t - b t) (n t)‖ ≤ 2 * H * ‖w t‖ := by
    intro t ht
    have hh := (hest t ht).1
    rw [joint, Fourth.cat_sub, sub_zero] at hh
    simpa only [B,n,ite_eq_left ht] using hh
  have hz : ∀ t ∈ D, n t = 0 ↔ w t = 0 := by
    intro t hd
    simpa only [n,ite_eq_left hd] using
      hc.visit_zero (hbase hd).2 (he t (hbase hd)) (hmp hd.2).1 (hr _ hd.2) (hest t hd).1
  have htests := chart_tests_from_frontier ht (chart_distance ht hD hH hcmp hcl)
  have hb' := chart_complete ht htype htests
  obtain ⟨hcl',hn⟩ := chart_clearance_limit ht hD hH hcmp hcl hw
  let L := fun u ↦ normalBlock m k (S u)
  obtain ⟨A,hentries⟩ := matrix_entry_limits ht hu hb htype L (hc.normal_def ho hu)
    (fun u hu' ↦ (hc.normal_bounds ho u hu').1)
  have hA := matrix_limit_from_entries (L := L ∘ b) ht hb hentries
  obtain ⟨_,hdet⟩ := normal_limit_det (H := H) ht hb hA
    (fun t h ↦ (hc.normal_bounds ho (b t) h.2).2)
  have hrelative (t : ℝ) (hd : t ∈ D) : ‖n t - chartAction A (w t)‖ ≤
      (‖L (b t) - A‖ + 16 * H ^ 4 * (δ (b t))⁻¹ * ‖w t‖) * ‖w t‖ := by
    apply normal_relative_bound
    rw [show n t = (Y (x t)).2 from by simp [n,hd]]
    exact normal_error (b t) (Y (x t)) (w t) (S (b t)) _ (hest t hd).2
  have hrel := normal_relative_small ht hD hH (fun t h ↦ hU.subset (hbase h).2) hsmall hA hrelative
  have hdir (e : Point k) (he : ‖e‖ = 1) (hw : {t ∈ J | w t ≠ 0} ∈ 𝓓) :=
    normalized_from_visits ht A hdet (normalized_on_visits ht hD hz A hdet hrel hw) e he
  exact ⟨η,hη,A,V,hv,hvd,hsub,Y,hY,hreg,hmp,B,n,hdet,hD,hr,hcoords,
    hcol,hcmp,hz,htests,hb',hcl',hn,hrel,hdir,direction_transfer ht hD hz A hdet hdir⟩

#print axioms chart_transfer_original
end DefinableGradient.NormalChart
