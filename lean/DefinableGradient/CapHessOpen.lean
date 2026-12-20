module

public import DefinableGradient.CapPassOriginal

/-! # Openness of the joint sign conditions by projection -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Cap.Boundary
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open WithLp Levels.Choice
variable {S : OMinimal} {n : ℕ+} {ρ Y θ : ℝ} {U 𝓣 O D G B μ ν N N' Θ V}
  (H : SignData S n ρ Y θ U 𝓣 O D G B μ ν N N' Θ V)
local notation "m" => n.val
local notation "X" => Point n × ℝ
include H

/-- Lemma 5.16 (lem:cap-hessian, it:cap-open). Joint openness in
the base and height via the open projection of the strict tests. -/
theorem joint_open (e : ℝ) (he : IsSign e) :
    IsOpen {z ∈ D | z.2 ∈ V e z.1} := by
  let A := {p : (Point n × ℝ) × Point n | p.1 ∈ D}
  have ho : IsOpen A := by
    exact (show IsOpen D by rw [H.domain]; exact H.openO.prod isOpen_Ioo).preimage
      continuous_fst
  have hm : MapsTo (fun p : (Point n × ℝ) × Point n ↦ p.1.1) A O := by
    intro p hp
    have h : p.1 ∈ D := hp
    rw [H.domain] at h
    exact h.1
  have hg := H.continuousG.comp continuous_fst.fst.continuousOn hm
  have hi := (Barrier.NoReturn.inv_cont H.continuousG
    (fun y hy ↦ (H.metric y hy).2.det_pos.ne')).comp continuous_fst.fst.continuousOn hm
  have hB := H.continuousB.comp continuous_fst.continuousOn
    (show MapsTo Prod.fst A D from fun _ h ↦ h)
  have hμ := H.continuousMu.comp continuous_fst.continuousOn
    (show MapsTo Prod.fst A D from fun _ h ↦ h)
  have hν := H.continuousNu.comp continuous_fst.continuousOn
    (show MapsTo Prod.fst A D from fun _ h ↦ h)
  let v := fun p : (Point n × ℝ) × Point n ↦ p.2.ofLp
  let R := fun p : (Point n × ℝ) × Point n ↦ v p ᵥ* B p.1 - (μ p.1).ofLp
  let t := fun p : (Point n × ℝ) × Point n ↦ (μ p.1).ofLp ⬝ᵥ v p - ν p.1
  have hv : ContinuousOn v A := ((PiLp.continuous_ofLp _ _).comp continuous_snd).continuousOn
  have hu := (PiLp.continuous_ofLp _ _).comp_continuousOn hμ
  have hR : ContinuousOn R A := continuousOn_iff_continuous_domRestrict.mpr
    ((hv.domRestrict.matrix_vecMul hB.domRestrict).sub hu.domRestrict)
  have ht : ContinuousOn t A := continuousOn_iff_continuous_domRestrict.mpr
    ((hu.domRestrict.dotProduct hv.domRestrict).sub hν.domRestrict)
  have hn : ContinuousOn (fun p ↦ √(v p ⬝ᵥ (G p.1.1 *ᵥ v p))) A :=
    continuousOn_iff_continuous_domRestrict.mpr
      (hv.domRestrict.dotProduct (hg.domRestrict.matrix_mulVec hv.domRestrict)).sqrt
  have hn' : ContinuousOn (fun p ↦ √(R p ⬝ᵥ ((G p.1.1)⁻¹ *ᵥ R p))) A :=
    continuousOn_iff_continuous_domRestrict.mpr
      (hR.domRestrict.dotProduct (hi.domRestrict.matrix_mulVec hR.domRestrict)).sqrt
  let P := {p ∈ A | √(v p ⬝ᵥ (G p.1.1 *ᵥ v p)) < Y ∧ 0 < e * t p ∧
    √(R p ⬝ᵥ ((G p.1.1)⁻¹ *ᵥ R p)) < θ * |t p|}
  have hp : IsOpen P := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨ha,h₁,h₂,h₃⟩
    have hd := ho.mem_nhds ha
    have h := (hn.continuousAt hd).tendsto
    have h' := (hn'.continuousAt hd).tendsto
    have ht' := (ht.continuousAt hd).tendsto
    filter_upwards [hd,h.eventually_lt_const h₁,(ht'.const_mul e).eventually_const_lt h₂,
      h'.eventually_lt (ht'.abs.const_mul θ) h₃] with p ha h₁ h₂ h₃
    exact ⟨ha,h₁,h₂,h₃⟩
  have heq : {z ∈ D | z.2 ∈ V e z.1} = Prod.fst '' P := by
    ext z
    constructor
    · rintro ⟨hd,hs⟩
      have hy := hm (show (z,0) ∈ A from hd)
      rw [H.test _ hy _ he] at hs
      obtain ⟨_,w,h₁,h₂,h₃⟩ := hs
      rw [H.norm _ hy] at h₁
      rw [H.theta _ hd] at h₂ h₃
      rw [H.dual _ hy] at h₃
      exact ⟨(z,w),⟨hd,h₁,h₂,h₃⟩,rfl⟩
    · rintro ⟨⟨z,w⟩,⟨hd,h₁,h₂,h₃⟩,rfl⟩
      have hy := hm hd
      have hs : z ∈ D := hd
      refine ⟨hs,?_⟩
      rw [H.test _ hy _ he]
      refine ⟨(show z ∈ O ×ˢ Ioo 0 ρ by rwa [← H.domain]).2,w,?_⟩
      rw [H.norm _ hy,H.theta _ hs,H.dual _ hy]
      exact ⟨h₁,h₂,h₃⟩
  rw [heq]
  exact isOpenMap_fst P hp

#print axioms joint_open

end DefinableGradient.Cap.Boundary
