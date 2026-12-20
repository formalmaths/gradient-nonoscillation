module

public import DefinableGradient.ReturnFirstGrid
public import DefinableGradient.ReturnFirstVisits
import Mathlib.Tactic.Linarith

/-! # Lemma 6.1 (lem:return-legs), energy separation on the two legs of an excursion -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return
open NormalChart Time Excursions

/-- Lemma 6.1 (lem:return-legs), the finite intersection argument
for a fixed pair in Z valid on every member of the time filter. -/
theorem First.fixed {C : Excursions.Data} {G : Set ℝ} {u : ℝ → ℝ}
    {c : ℝ → Point C.m} {l : ℕ+} {α : Point l} {h : Point C.m → Point l}
    (hall : ∀ D ∈ C.𝓓, ∃ p : Fin l × Fin l, 63 * (1 / 8192) ≤ α p.2 - α p.1 ∧
      First.test G u C.energy c h p D) :
    ∃ p : Fin l × Fin l, 63 * (1 / 8192) ≤ α p.2 - α p.1 ∧
      ∀ D ∈ C.𝓓, First.test G u C.energy c h p D := by
  classical
  let Z := {p : Fin l × Fin l | 63 * (1 / 8192) ≤ α p.2 - α p.1}
  by_contra! hbad
  have bad (p : Z) : ∃ D ∈ C.𝓓, ¬ First.test G u C.energy c h p.val D :=
    hbad p.val p.property
  choose D hD hnot using bad
  obtain ⟨K,hK,_,hsub⟩ := C.time.restrictFinite C.time.self_mem D hD Finset.univ
  obtain ⟨p,hp,t₁,t₂,t₃,t₄,hX,hI,h₁,h₂⟩ := hall K hK
  let z : Z := ⟨p,hp⟩
  exact hnot z ⟨t₁,t₂,t₃,t₄,hX,hI.trans (hsub z (Finset.mem_univ _)),h₁,h₂⟩

#print axioms First.fixed

/-- Lemma 6.1 (lem:return-legs), energy separation on the two legs
of an excursion. Original proof, including the mass and return assertions. -/
theorem return_legs_original : ReturnLegsStatement := by
  intro C a ha A hA W _ _ _ hreg hr G hG hs u hu L H c _ hc w _ hb hm work htoll l α h hg
  let R := abs '' (w '' (W ×ˢ univ))
  let m : ℝ := 1 + sSup R
  have hR : BddAbove R := by
    obtain ⟨K,hK⟩ := hb.exists_norm_le
    refine ⟨K,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    simpa only [Real.norm_eq_abs] using hK x hx
  have hw (t) (ht : t ∈ L) : |work t| ≤ m := by
    have he : |work t| ∈ R :=
      mem_image_of_mem abs (mem_image_of_mem w
        (show (c t,C.energy t) ∈ W ×ˢ univ from ⟨hc ht,mem_univ _⟩))
    exact (le_csSup hR he).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨k,hk⟩ := exists_nat_gt (2 * m * 8192 / 48)
  let q := k + 1
  have hqm : 2 * m < 48 * ((q : ℝ) - 1) * (1 / 8192) := by
    simp only [q,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    linarith
  have hall (D) (hD : D ∈ C.𝓓) : ∃ p : Fin l × Fin l,
      63 * (1 / 8192) ≤ α p.2 - α p.1 ∧ First.test G u C.energy c h p D := by
    obtain ⟨τ,ho,hv,hB,hcont⟩ := First.visits C ha hA hreg hr hG hs hu hD q
    have hτ (i) : τ i ∈ Icc (τ 0) (τ (Fin.last (2 * q))) :=
      ⟨ho.monotone (Fin.zero_le _),ho.monotone (Fin.le_last _)⟩
    have h₀ := hv 0
    have h₁ := hv (Fin.last (2 * q))
    rw [ite_eq_left (by rfl)] at h₀
    rw [ite_eq_left (show (Fin.last (2 * q)).val % 2 = 0 by simp)] at h₁
    obtain ⟨t₁,t₂,t₃,t₄,hX,hsub,hpos⟩ := First.select hcont (by linarith) (by linarith)
      hB (fun _ ht ↦ (hu _ ht).1) (Nat.succ_pos _) hqm τ ho hτ hv hw htoll
    exact First.pair (e := C.energy) hc hm hg htoll hX hsub hpos
  obtain ⟨⟨i,j⟩,hsep,htest⟩ := First.fixed (C := C) hall
  change 63 * (1 / 8192) ≤ α j - α i at hsep
  have hcoord (r : Fin l) : ContinuousOn (fun y ↦ h y r) W ∧
      C.S.DefScalar W (fun y ↦ h y r) :=
    ⟨(PiLp.continuous_apply 2 (fun _ : Fin l ↦ ℝ) r).comp_continuousOn hg.1,
      RankAux.coord_def (WidthVisits.access C ha).1 l.pos hg.2.1 r⟩
  refine ⟨fun y ↦ h y i,fun y ↦ h y j,(hcoord i).1,(hcoord j).1,
    (hcoord i).2,(hcoord j).2,?_,?_⟩
  · intro y hy
    have hi := (abs_le.mp (hg.2.2.2 _ hy i 0).1).2
    have hj := (abs_le.mp (hg.2.2.2 _ hy j 0).1).1
    have hmass : 61 * (1 / 8192) ≤ w (y,h y j) - w (y,h y i) := by linarith
    refine ⟨lt_of_not_ge (fun h' ↦ ?_),by linarith⟩
    have he : w (y,h y j) ≤ w (y,h y i) := hm y hy h'
    linarith
  · intro D hD
    obtain ⟨t₁,t₂,t₃,t₄,⟨h₁,h₂,h₃,h₄,h₁₂,h₂₃,h₃₄,hI,hu₁,hu₄,hu₂,hu₃,hlegs⟩,
      hsub,hleft,hright⟩ := htest D hD
    exact ⟨t₁,h₁,t₂,h₂,t₃,h₃,t₄,h₄,h₁₂,h₂₃,h₃₄,hI,hu₁,hu₄,hu₂,hu₃,hlegs,
      hsub,hleft,hright⟩

#print axioms return_legs_original

end DefinableGradient.Return
