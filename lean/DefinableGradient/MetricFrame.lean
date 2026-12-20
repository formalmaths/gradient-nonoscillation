module

public import DefinableGradient.FrameLocal
public import DefinableGradient.FrameRestriction
public import DefinableGradient.FrameRegular
public import DefinableGradient.FramePoint
import Mathlib.Tactic.Linarith

/-! # The metric normal frame -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace DefinableGradient.NormalChart
open Time Formula Minimum OMinimal

open FrameSmooth FrameRows
/-- Lemma 2.46 (nri:s2:frame), all twelve conclusions. -/
theorem metric_frame : FrameStatement := by
  intro 𝓢 m k L ε β 𝔹 M J 𝓓 b h P 𝓤 M₀ E f j hj
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact frame_point 𝓢 k L ε β 𝔹 M J 𝓓 b h P 𝓤 M₀ E f j hj
  obtain ⟨K,hK,hL,r,hr,_,hs,hLip,hA,hM⟩ := f.local_bounds
  obtain ⟨W,hWr,ho,hw,hl,h0,hP,hdef,hp,hmc⟩ := f.smooth_base hm j r hr hs
  have hW := hWr.trans hs
  have hp1 : ContDiffOn ℝ 1 P W := hp.of_le (by exact_mod_cast Nat.succ_pos j.val)
  obtain ⟨N,hN,hn,hid⟩ := f.regular_frame hm hW ho hw j.val hp hmc hP hdef
  have hc (u) (hu : u ∈ W) := f.control hK ho hp1 hu (hA u) (hM u (hWr hu))
    (N u) (hid u hu).1 (hid u hu).2
  obtain ⟨U,hU,hu,hdu,hlu,he⟩ := weighted_blocks (k := k) (j := j) (d := m + k.val)
    hm rfl hj hK f.time f.complete ho hw hl hP hN hp hn (fun u _ ↦ hA u)
    (fun u h ↦ (hc u h).2.2)
  let d := m + k.val
  let H : ℝ := (4 + 8 * (d : ℝ) ^ 2) * K ^ 3
  have hd := Nat.add_pos_right m k.pos
  have h₁ : K ^ 2 ≤ H := by
    refine (show K ^ 2 ≤ K ^ 3 from pow_le_pow_right₀ hK (by decide)).trans ?_
    exact le_mul_of_one_le_left (by positivity) (by nlinarith [sq_nonneg (d : ℝ)])
  have hH : 1 ≤ H := (one_le_pow₀ hK).trans h₁
  have hdc : U = cappedDistance U ⁻¹' Ioc 0 1 := by
    ext u
    exact ((Set.ext_iff.mp (TransferBase.cap_domain hu) u)).trans
      (and_iff_left (cap_range U u).2).symm
  refine ⟨H,hH,U,hU.trans hW,hu,hdu,cappedDistance U,TransferBase.cap_def hdu,
    cap_range U,upper m k.val ∘ N, lower m k.val ∘ N,N,
    (upper m k.val).contDiff.comp_contDiffOn (hn.mono hU),
    (lower m k.val).contDiff.comp_contDiffOn (hn.mono hU),hn.mono hU,
    𝓢.defMap_subset hm (Nat.mul_pos hd k.pos) hN hdu hU,hlu,
    fun u _ ↦ halves (N u),hp.mono hU,hmc.mono hU,fun _ hz ↦ h0 (hU hz),hdc,
    fun _ ↦ rfl,fun _ _ hz ↦ (hm.ne' hz).elim,?_,fun u h ↦ (hid u (hU h)).1,
    fun u h ↦ (hid u (hU h)).2,?_,?_⟩
  · intro u h
    exact (f.restricted_derivative K hK hL hLip hW ho u (hU h.1) h.2).trans
      (mul_le_mul_of_nonneg_right h₁ (by positivity))
  · intro u h
    exact f.transverse ho hp1 (RankAux.regular_h f.graph hp1) hW u (hU h) (N u)
      (hid u (hU h)).1 (hid u (hU h)).2
  · rintro u h S g rfl rfl
    exact ⟨(hc u (hU h)).1,final_estimate hK (Nat.le_add_right m k.val) hd
      (hc u (hU h)).2.1 (he u h)⟩
#print axioms metric_frame

end DefinableGradient.NormalChart
