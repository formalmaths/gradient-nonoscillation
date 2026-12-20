module

public import DefinableGradient.ReturnFirstWork
public import DefinableGradient.ExteriorVisitOriginal
public import DefinableGradient.Recurrence
import Mathlib.Tactic.Linarith

/-! # Lemma 6.1 (lem:return-legs), the two recurrent sets and their alternating visits -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.First
open NormalChart Time Excursions

open Blocks
variable (C : Excursions.Data) {A : Set (Point C.m)} {a : Point C.m → ℝ}
    {G D : Set ℝ} {u : ℝ → ℝ}

/-- Lemma 6.1 (lem:return-legs), eq:legs-visits. Restrict both recurrence
assertions to G, then apply the ordered visits of Lemma 2.29 to D ∩ G.
The prescribed radial quotient is continuous on the resulting compact hull. -/
theorem visits (ha : a ∈ C.accessed) (hA : A ∈ C.baseFamily) (hc : ContDiffOn ℝ 3 a A)
    (hr : Recurrent C.J C.𝓓 (C.J \ C.cut a (1 / 16)))
    (hG : G ∈ C.𝓓) (hs : G ⊆ C.𝓙 ∩ C.B ⁻¹' A)
    (hu : ∀ t ∈ G, 0 ≤ u t ∧ u t = (a (C.B t))⁻¹ * C.ρ t)
    (hD : D ∈ C.𝓓) (q : ℕ) :
    ∃ τ : Fin (2 * q + 1) → ℝ, StrictMono τ ∧
      (∀ i : Fin (2 * q + 1), if i.val % 2 = 0 then u (τ i) < 1/16 else 2 < u (τ i)) ∧
      Icc (τ 0) (τ (Fin.last (2 * q))) ⊆ D ∩ G ∧
      ContinuousOn u (Icc (τ 0) (τ (Fin.last (2 * q)))) := by
  let v := fun t ↦ (a (C.B t))⁻¹ • C.n t
  have hh := (visits_original C a ha v (fun _ _ ↦ rfl)).1 2 (by norm_num)
  have pos (t) (ht : t ∈ G) := ha.1.1 _ (hA.1 (hs ht).2)
  have huv (t) (ht : t ∈ G) : u t = ‖v t‖ := by
    rw [(hu _ ht).2,(C.radii.2.2 t (hs ht).1).2]
    simp only [v,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pos t ht))]
  have restrict {E R : Set ℝ} (he : Recurrent C.J C.𝓓 E) (h : G ∩ E ⊆ R) :
      Recurrent C.J C.𝓓 R := by
    intro hbad
    exact he (C.time.upward (C.time.inter hG hbad)
      (fun _ ht ↦ ⟨ht.2.1, fun h' ↦ ht.2.2 (h ⟨ht.1,h'⟩)⟩) sdiff_subset)
  have hlow : Recurrent C.J C.𝓓 {t ∈ G | u t < 1/16} := by
    apply restrict hr
    intro t ht
    refine ⟨ht.1,?_⟩
    rw [(hu t ht.1).2,inv_mul_lt_iff₀ (pos t ht.1),mul_comm]
    exact lt_of_not_ge (fun h ↦ ht.2.2 ⟨(hs ht.1).1,h⟩)
  have hhigh : Recurrent C.J C.𝓓 {t ∈ G | 2 < u t} :=
    restrict hh (fun _ ht ↦ ⟨ht.1,(huv _ ht.1).symm ▸ ht.2.2⟩)
  let R := fun i : Fin (2 * q + 1) ↦ if i.val % 2 = 0 then {t ∈ G | u t < 1/16}
    else {t ∈ G | 2 < u t}
  have hR (i) : R i ⊆ C.J := by
    unfold R
    split <;> exact fun _ h ↦ C.time.domain hG h.1
  have hrec (i) : Recurrent C.J C.𝓓 (R i) := by
    unfold R
    split
    · exact hlow
    · exact hhigh
  have hmax : MaximalTimeFilter (d := dim C.m C.k) C.J C.𝓓 C.x C.A :=
    ⟨C.time,C.alternation,C.maximal⟩
  obtain ⟨I,⟨x,_,y,_,_,rfl⟩,hsub,τ,hτ,ho⟩ :=
    ordered_visits hmax (C.time.inter hD hG) (Nat.succ_pos _) R hR hrec
  have hB := (Icc_subset_Icc (hτ 0).1.1 (hτ (Fin.last (2 * q))).1.2).trans hsub
  have hj : Icc (τ 0) (τ (Fin.last (2 * q))) ⊆ C.𝓙 := fun _ ht ↦ (hs (hB ht).2).1
  refine ⟨τ,ho,?_,hB,?_⟩
  · intro i
    have hi := (hτ i).2
    unfold R at hi
    split <;> rename_i h
    · rw [ite_eq_left h] at hi
      exact hi.2
    · rw [ite_eq_right h] at hi
      exact hi.2
  · have hbase : ContinuousOn C.B (Icc (τ 0) (τ (Fin.last (2 * q)))) :=
      (Barrier.NoReturn.visits_data C.toNormal).2.continuousOn.fst.mono hj
    have hcomp := hc.continuousOn.comp hbase (fun _ ht ↦ (hs (hB ht).2).2)
    exact ((hcomp.inv₀ (fun t ht ↦ (pos t (hB ht).2).ne')).mul
      (C.radii.2.1.mono hj)).congr (fun _ ht ↦ (hu _ (hB ht).2).2)

#print axioms visits

end DefinableGradient.Return.First
