module

public import DefinableGradient.ReturnExclusionRootResidual
import Mathlib.Tactic.Linarith

/-! # Proposition 6.8 (prop:return), the graph of the radial placement -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

variable (C : Excursions.Data)

variable {n : ℕ} {ξ p : Point n → Point C.m} {h R : Point n → ℝ}
    {Y : Point n → Point (C.m + 1)}

/-- Proposition 6.8 (prop:return), the test for 𝖷 with arbitrary
definable term substitutions. Quantify over all possible roots and
require that the root set be exactly the singleton in the first m
coordinates of Y. The last coordinate is h′R. -/
theorem root_test (hm : 1 ≤ C.m) (hn : 0 < n) (hx : Tuple ξ)
    (hh : Term h) (hp : Tuple p) (hr : Term R) (hy : Tuple Y) :
    Test C.S (fun t ↦ (ξ t, h t, p t) ∈ rootParameters C ∧
      R t ∈ uniqueRadii C (ξ t, h t, p t) ∧ Y t = rootPoint C (ξ t, h t, p t) (R t)) := by
  have hπ : Test C.S (fun t ↦ (ξ t,h t,p t) ∈ rootParameters C) := by
    apply iff_test ((hx.mem hn hm C.base.2).conj ((Formula.const 0).lt hh C.S))
    exact fun _ ↦ ⟨fun h ↦ ⟨h.1,h.2,mem_univ _⟩,fun h ↦ ⟨h.1,h.2.1⟩⟩
  have hu : Tuple (fun t ↦ fstCoord C.m 1 (Y t)) := fun i ↦ hy (i.castAdd 1)
  have hs : Test C.S (fun t ↦ ∀ x : Point C.m,
      ((ξ t,h t,p t) ∈ rootParameters C ∧ x ∈ rootSet C (ξ t,h t,p t) (R t)) ↔
        x = fstCoord C.m 1 (Y t)) := by
    apply all_points hn hm
    have h₁ := root_set_test C hm (Nat.add_pos_left hn _) (hx.lift C.m) (hh.lift C.m)
      (hp.lift C.m) (hr.lift C.m) (second n C.m)
    have h₂ := (second n C.m).eq (hu.lift C.m) C.S
    exact iff_test ((both h₁ h₂).conj (both h₂ h₁))
      (fun _ ↦ ⟨fun h ↦ ⟨h.1,h.2⟩,fun h ↦ ⟨h.mp,h.mpr⟩⟩)
  have he := (hy (Fin.last C.m)).eq (hh.mul hr) C.S
  apply iff_test (hπ.conj (((Formula.const 0).lt hr C.S).conj (hs.conj he)))
  intro t
  rw [root_iff]
  apply and_congr_right
  intro hπ'
  simp only [hπ',true_and,Set.ext_iff,mem_singleton_iff]

#print axioms root_test

open Levels.Choice

/-- Proposition 6.8 (prop:return), definability of 𝖷 after
eq:return-row-graph, packed in order ξ, h′, p′, R, Y. -/
theorem root_graph_def (hm : 1 ≤ C.m) :
    C.S.DefSet ((fun z ↦ concatenate (Cap.pair
      (concatenate (Cap.pair (z.1.1, z.1.2.1)) z.1.2.2, z.2.1)) z.2.2) '' rootGraph C) := by
  let m := C.m
  let a := m + 1 + m
  let n := a + 1 + (m + 1)
  let b := fun t ↦ fstCoord a 1 (fstCoord (a+1) (m+1) t)
  let x := fun t ↦ readPair (fstCoord (m+1) m (b t))
  let p := fun t ↦ last (m+1) m (b t)
  let r := fun t ↦ last a 1 (fstCoord (a+1) (m+1) t) 0
  let y := last (a+1) (m+1)
  have hn : 0 < n := Nat.succ_pos _
  have hb : Tuple b := fun i ↦ first (a+1) (m+1) (i.castAdd 1)
  have hx : Tuple (fun t ↦ (x t).1) := fun i ↦ hb ((i.castAdd 1).castAdd m)
  have hh : Term (fun t ↦ (x t).2) := hb (((0 : Fin 1).natAdd m).castAdd m)
  have hp : Tuple p := fun i ↦ hb (i.natAdd (m+1))
  have hr : Term r := first (a+1) (m+1) ((0 : Fin 1).natAdd a)
  have hy : Tuple y := second _ _
  apply iff_test (root_test C hm hn hx hh hp hr hy)
  intro t
  constructor
  · intro h
    refine ⟨(((x t).1,(x t).2,p t),r t,y t),h,?_⟩
    dsimp only [x,p,b,r,y]
    rw [Prod.mk.eta,pair_read,split_coords]
    have h₁ := pair_read (fstCoord (a+1) (m+1) t)
    unfold readPair at h₁
    rw [h₁,split_coords]
  · rintro ⟨⟨⟨ξ,h,p'⟩,R',Y'⟩,hz,rfl⟩
    simp only [x,p,b,r,y,Cap.pair,readPair,fstCoord_concat,last_concat]
    exact hz

#print axioms root_graph_def

end DefinableGradient.Polar.Exclusion

