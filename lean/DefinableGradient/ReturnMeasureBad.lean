module

public import DefinableGradient.ReturnMeasureBadLines
import Mathlib.Tactic.Linarith

/-! # Lemma 6.3 (nri:centralmeasure), the exceptional radii are Borel measurable -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.Central
open OMinimal Formula Minimum MeasureTheory

variable {𝓢 : OMinimal} {n N : ℕ+} {ρ γ α β : ℝ} {I J D S h M DE DR B}

/-- Lemma 6.3 (nri:centralmeasure), definability of the set B in
nri:inverse. Quantify over E, h(E) and both partial derivative values. -/
theorem bad_def (H : CentralData 𝓢 n N ρ γ α β I J D S h M DE DR B) :
    𝓢.DefSet {x : Point 1 | x 0 ∈ B} := by
  have ht : Test 𝓢 (fun x : Point 1 ↦ x 0 ∈ I ∧ ¬∃ E y a b : ℝ,
      coords (E,y) ∈ (fun E ↦ coords (E, h E)) '' J ∧
      ((x 0, E) ∈ D ∧ a = energy S (x 0) E ∧ b = radial S (x 0) E) ∧
      a ≤ γ * y ∧ -γ ≤ b ∧ b ≤ γ) := by
    have hi : Convex ℝ I := by rw [H.radii]; exact convex_Ioo _ _
    apply Test.conj ((coord 0).inSet 𝓢 hi)
    apply Test.neg
    apply exists_real one_pos
    apply exists_real (Nat.succ_pos _)
    apply exists_real (Nat.succ_pos _)
    apply exists_real (Nat.succ_pos _)
    have hR := ((((coord (0 : Fin 1)).lift 1).lift 1).lift 1).lift 1
    have hE := (((second 1 1 0).lift 1).lift 1).lift 1
    have hy := ((second 2 1 0).lift 1).lift 1
    have ha := (second 3 1 0).lift 1
    have hb := second 4 1 0
    apply Test.conj ((hE.single.cat hy.single).mem (Nat.succ_pos _) (by decide) H.defh)
    apply Test.conj (partial_test H (Nat.succ_pos _) hR hE ha hb)
    exact (ha.le ((Formula.const γ).mul hy) 𝓢).conj
      (((Formula.const (-γ)).le hb 𝓢).conj (hb.le (Formula.const γ) 𝓢))
  apply iff_test ht (Q := fun x ↦ x 0 ∈ B)
  intro x
  rw [H.bad]
  apply and_congr_right
  intro hx
  apply not_congr
  constructor
  · rintro ⟨E,y,a,b,⟨u,hu,he⟩,⟨hd,rfl,rfl⟩,ha,hb⟩
    have heq : (u,h u) = (E,y) :=
      Function.LeftInverse.injective
        (show Function.LeftInverse (fun z : Point 2 ↦ (z 0,z 1)) coords from decode_coords) he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
    exact ⟨_,(H.energyFiber _ hx).symm ▸ (show _ ∈ {E ∈ J | (x 0,E) ∈ D} from ⟨hu,hd⟩),
      ha,abs_le.mpr hb⟩
  · rintro ⟨E,hE,ha,hb⟩
    rw [H.energyFiber _ hx] at hE
    exact ⟨E,h E,energy S (x 0) E,radial S (x 0) E,⟨E,hE.1,rfl⟩,⟨hE.2,rfl,rfl⟩,
      ha,abs_le.mp hb⟩

#print axioms bad_def

/-- Lemma 6.3 (nri:centralmeasure), the measurability assertion
preceding eq:return-missing. On the real line B is a finite union
of convex sets, each Borel by order connectedness. -/
theorem bad_measurable (H : CentralData 𝓢 n N ρ γ α β I J D S h M DE DR B) :
    MeasurableSet B := by
  obtain ⟨P,hf,hc,he⟩ := 𝓢.line ((𝓢.defSet_pos one_pos _).mp (bad_def H))
  change ⋃₀ P = B at he
  rw [← he]
  exact hf.measurableSet_sUnion (fun C hC ↦ (hc C hC).ordConnected.measurableSet)

#print axioms bad_measurable

end DefinableGradient.Return.Central
