module

public import DefinableGradient.TransferDirection
public import DefinableGradient.TransferBase
public import DefinableGradient.TransferError
public import DefinableGradient.TransferTube
import Mathlib.Tactic.Linarith

/-! # Transfer to normal coordinates on a time filter -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator
namespace DefinableGradient.NormalChart
open Formula Minimum OMinimal

open Time

/-- Lemma 2.47 (nri:s2:chart), all thirteen conclusions. -/
theorem chart_transfer : TransferStatement := by
  intro 𝓢 m p k H J 𝓓 ht U δ h N P S Φ ho hu hd hc x b w hb hx he htype hcl hw
  obtain ⟨hdef,hδ,hU,hsmall⟩ := transfer_distance ht ho hu hd hb hcl hw
  let a := (8 * H ^ 2)⁻¹
  let τ := (4 * H)⁻¹ * a
  let η := (8 * H ^ 2)⁻¹ * τ
  have hH := hc.bound
  have hp := zero_lt_one.trans_le hH
  have hτ : 0 < τ := by unfold τ a; positivity
  have hη : η ∈ Ioo (0 : ℝ) 1 := by
    have hhalf := (collar_constants hH (a := a) (τ := τ) (η := η) rfl rfl rfl).2.2.1
    have hpos : 0 < η := by unfold η; positivity
    exact ⟨hpos, by nlinarith⟩
  let V := visitsTube U h δ τ
  obtain ⟨hv,hvd,hsub⟩ := hc.tube_data hdef hδ hU τ
  obtain ⟨Y,hY,hreg,hmp,hr,herr,hcol⟩ := chart_inverse 𝓢 m p k H δ U h N P S Φ hc
    hdef hδ hU a τ η rfl rfl rfl V hsub rfl
  let D := J ∩ x ⁻¹' V
  have hvis : D = (J ∩ b ⁻¹' U) ∩ {t ∈ J | ‖w t‖ < τ * δ (b t)} := hc.visits τ hx he
  have hD : D ∈ 𝓓 := by rw [hvis]; exact ht.inter hb (hsmall τ hτ)
  have hbase : D ⊆ J ∩ b ⁻¹' U := by rw [hvis]; exact inter_subset_left
  let B := fun t ↦ (Y (x t)).1
  let n := fun t ↦ (Y (x t)).2
  have hest (t : ℝ) (hd : t ∈ D) :=
    herr (b t) (hbase hd).2 (w t) (x t) hd.2 (he t (hbase hd))
  have hcmp : ∀ t ∈ D, ‖concatenate (B t - b t) (n t)‖ ≤ 2 * H * ‖w t‖ := by
    intro t ht
    have hh := (hest t ht).1
    rw [joint, Fourth.cat_sub, sub_zero] at hh
    exact hh
  have hz : ∀ t ∈ D, n t = 0 ↔ w t = 0 := fun t hd ↦
    hc.visit_zero (hbase hd).2 (he t (hbase hd)) (hmp hd.2).1 (hr _ hd.2) (hest t hd).1
  have htests := transfer_tests ht hD hH hcmp hcl
  have hb' := chart_complete ht htype htests
  obtain ⟨hcl',hn⟩ := chart_clearance_limit ht hD hH hcmp hcl hw
  let L := fun u ↦ normalBlock m k (S u)
  obtain ⟨A,hA⟩ := matrix_limit ht hu hb htype L (hc.normal_def ho hu)
    (fun u hu' ↦ (hc.normal_bounds ho u hu').1)
  have hdet := limit_det (H := H) ht hA (fun t h ↦ (hc.normal_bounds ho (b t) h.2).2)
  have hrel := transfer_error (n := n) ht hD hH hU hsmall hA
    (fun t hd ↦ normal_error (b t) (Y (x t)) (w t) (S (b t)) _ (hest t hd).2)
  have hdir := normalized_transfer ht A hdet hrel
  exact ⟨η,hη,A,V,hv,hvd,hsub,Y,hY,hreg,hmp,B,n,hdet,hD,hr,fun _ _ ↦ rfl,
    hcol,hcmp,hz,htests,hb',hcl',hn,hrel,hdir,direction_transfer ht hD hz A hdet hdir⟩

#print axioms chart_transfer
end DefinableGradient.NormalChart
