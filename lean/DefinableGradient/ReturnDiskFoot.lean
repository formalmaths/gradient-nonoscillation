module

public import DefinableGradient.ReturnDiskFootGraph
public import DefinableGradient.ReturnDiskFootChain
import Mathlib.Tactic.Linarith

/-! # Lemma 6.5 (lem:return-work), uniform control of the additional observations -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.DiskWork
open Filter Topology MeasureTheory OMinimal Formula Minimum WithLp NormalChart

variable (C : Anchored) {W : Set (Point C.m)} {q : ℕ} {Z : Point C.m → Point q}
    {y : Point C.m} {R ε : ℝ}

local notation "𝓘" => Icc (1 / 2 : ℝ) 1

/-- Lemma 6.5 (lem:return-work), eq:return-extra-small on 𝒢. Evaluate the
clearance estimate for 𝖹 on the foot in the one-width ball and use
eq:return-foot at a sufficiently small tolerance. -/
theorem extra_uniform (hq : 0 < q) (hW : W ∈ C.family) (ho : IsOpen W)
    (hc : ContDiffOn ℝ 1 Z W) (hb : Bornology.IsBounded (Z '' W)) (hd : C.S.DefMap W Z)
    (hε : 0 < ε) :
    ∃ V ∈ C.family, ∀ y ∈ V, ∀ R ∈ 𝓘,
      ‖deriv (fun s ↦ extra C Z (y, s)) R‖ + |extra C Z (y, R) (Fin.last q) - 1| ≤ ε := by
  obtain ⟨A,hA,h⟩ := C.toWidth.observation (q := ⟨q,hq⟩) one_pos one_pos hW ho hc hb hd
  obtain ⟨B,hB,hs,hf⟩ := foot_small C Z (ε := min (ε / 5) 1) (by positivity)
  refine ⟨_,C.toWidth.complete_family.inter_mem hA hB,?_⟩
  rintro y ⟨hy,hy'⟩ R hR
  have hu := C.width.2.1 _ (hA.1 hy)
  have hi := radius_mem C hR
  have hw := hs hy'
  let z := diskFoot C (y,R)
  obtain ⟨hz,hk⟩ := h y hy z (foot_ball C hw hi).2
  have hZ : C.a y * ‖fderiv ℝ Z z‖ ≤ 1 :=
    (le_add_of_nonneg_left (by positivity)).trans hk
  have ha : ‖fderiv ℝ C.a z‖ ≤ 1 :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans
      ((le_add_of_nonneg_right (mul_nonneg hu.le (norm_nonneg _))).trans hk)
  have hf' := hf y hy' R hR
  have ht := (le_add_of_nonneg_left
    (mul_nonneg (inv_nonneg.mpr hu.le) (norm_nonneg _))).trans (hf'.trans (min_le_right _ _))
  have hr : extra C Z (y,R) (Fin.last q) ≤ 2 := by linarith only [(abs_le.mp ht).2]
  have he := extra_bound C ho hc (y := y) (R := R) ⟨⟨hw,hi⟩,hz⟩ hZ ha hr
  linarith only [he,hf'.trans (min_le_left _ _),abs_nonneg (extra C Z (y,R) (Fin.last q) - 1)]

#print axioms extra_uniform

/-- Lemma 6.5 (lem:return-work). The open domain,
definable C¹ observation, bounded restriction to 𝒩, derivative bound one,
and the uniform estimate eq:return-extra-small on that restriction. -/
theorem extra_small (hq : 0 < q) (hW : W ∈ C.family) (ho : IsOpen W)
    (hc : ContDiffOn ℝ 1 Z W) (hb : Bornology.IsBounded (Z '' W)) (hd : C.S.DefMap W Z) :
    IsOpen (extraDomain C W) ∧ DefProduct C.S (extraDomain C W) ∧
    Cap.DefGraph C.S (extraDomain C W) (extra C Z) ∧ ContDiffOn ℝ 1 (extra C Z) (extraDomain C W) ∧
    ∃ N ∈ C.family, IsOpen N ∧ N ⊆ C.W ∧ N ×ˢ 𝓘 ⊆ extraDomain C W ∧
      Bornology.IsBounded (extra C Z '' (N ×ˢ 𝓘)) ∧
      (∀ y ∈ N, ∀ R ∈ 𝓘, ‖deriv (fun s ↦ extra C Z (y, s)) R‖ ≤ 1) ∧
      ∀ ε > (0 : ℝ), ∃ V ∈ C.family, ∀ y ∈ N, ∀ R ∈ 𝓘, y ∈ V →
        ‖deriv (fun s ↦ extra C Z (y, s)) R‖ + |extra C Z (y, R) (Fin.last q) - 1| ≤ ε := by
  obtain ⟨G,hG,_,hs,hg⟩ := foot_domain C hW
  obtain ⟨ha,hc'⟩ := extra_smooth C hW ho hc
  obtain ⟨hd',hf⟩ := extra_def C hW hd
  obtain ⟨V,hV,hv⟩ := extra_uniform C hq hW ho hc hb hd one_pos
  have hm := C.toWidth.complete_family
  let N := interior (G ∩ V)
  have hn : N ∈ C.family := hm.interior_mem (hm.inter_mem hG hV)
  have hng : N ⊆ G := interior_subset.trans inter_subset_left
  have hnv : N ⊆ V := interior_subset.trans inter_subset_right
  have hsub : N ×ˢ 𝓘 ⊆ extraDomain C W := fun _ hz ↦ hg ⟨hng hz.1,hz.2⟩
  refine ⟨ha,hd',hf,hc',N,hn,isOpen_interior,hng.trans hs,hsub,?_,?_,?_⟩
  · obtain ⟨K,hK⟩ := hb.exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨K + 2,?_⟩
    rintro _ ⟨⟨y,R⟩,h,rfl⟩
    have he := hv y (hnv h.1) R h.2
    have hr := (le_add_of_nonneg_left (norm_nonneg _)).trans he
    rw [extra_last] at hr
    have hl := abs_le.mp hr
    exact (append_bound _ _).trans
      (add_le_add (hK _ (mem_image_of_mem Z (hsub h).2))
        (abs_le.mpr ⟨by linarith only [hl.1],by linarith only [hl.2]⟩))
  · exact fun y hy R hR ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans (hv y (hnv hy) R hR)
  · intro ε hε
    obtain ⟨D,hD,h⟩ := extra_uniform C hq hW ho hc hb hd hε
    exact ⟨D,hD,fun y _ R hR hy ↦ h y hy R hR⟩

#print axioms extra_small

end DefinableGradient.Return.DiskWork

