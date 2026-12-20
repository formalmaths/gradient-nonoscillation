module

public import DefinableGradient.CapRangeEnergy

/-! # Open base, included sections and bounded bands -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Components
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Polar ExteriorOrder Levels.BandCells ScalarCounts WithLp
variable (D : CapData) {O : Set (Point (D.C.m + 1))} {y : Point (D.C.m + 1)}

/-- Lemma 5.2 (lem:cap-components, eq:cap-cells). Cylindrical decomposition,
followed by the choice of one full-dimensional open base. -/
theorem cells :
    ∃ O ∈ D.C.polarFamily, IsOpen O ∧ O ⊆ smallDomain D.C ∧
      ∃ (q : ℕ) (h : Fin q → Point (D.C.m + 1) → ℝ),
      (∀ i, D.C.S.DefScalar univ (h i)) ∧ (∀ i, ContinuousOn (h i) O) ∧
      (∀ x ∈ O, StrictMono (fun i ↦ h i x)) ∧ StackCompatible O h (jointRange D) := by
  have ht := ExteriorOrder.complete D.C
  obtain ⟨F,hF,hp,h⟩ := regular_stacks (Nat.succ_pos D.C.m) ht.base
    (A := fun _ : Unit ↦ jointRange D) (fun _ ↦ range_def D)
  have : Finite F := hF.to_subtype
  have hs : smallDomain D.C ∈ ExteriorOrder.family D.C :=
    ⟨(ExteriorOrder.small D.C).1,Subset.rfl⟩
  have hc (x) (hx : x ∈ smallDomain D.C) : ∃ i : F, x ∈ i.val := by
    obtain ⟨i,⟨hi,hx⟩,_⟩ := hp.2 x hx
    exact ⟨⟨i,hi⟩,hx⟩
  obtain ⟨i,hi⟩ := Rows.finite_case ht hs (A := fun i : F ↦ i.val)
    (fun i ↦ (hp.1 _ i.property).1) (fun i ↦ (h _ i.property).1) hc
  obtain ⟨_,q,f,hd,hr,hf,ha⟩ := h _ i.property
  have ho := ht.interior_mem hi
  refine ⟨_,ho.1,isOpen_interior,ho.2,q,f,hd,
    fun j ↦ (hr j).continuousOn.mono interior_subset,fun _ hx ↦ hf _ (interior_subset hx),?_,?_⟩
  · intro j
    have hsub : stackSection (interior i.val) f j ⊆ stackSection i.val f j :=
      image_mono interior_subset
    exact ((ha ()).1 j).imp (hsub.trans ·) (fun h ↦ h.mono_left hsub)
  · intro j
    have hsub : stackBand (interior i.val) f j ⊆ stackBand i.val f j := by
      rintro _ ⟨x,hx,hx'⟩
      exact ⟨x,interior_subset hx,hx'⟩
    exact ((ha ()).2 j).imp (hsub.trans ·) (fun h ↦ h.mono_left hsub)

/-- Lemma 5.2 (lem:cap-components, eq:cap-cells). The sets A and B of
included graphs and open bands. B contains neither exterior band. -/
theorem included {q : ℕ} {h : Fin q → Point (D.C.m + 1) → ℝ}
    (ho : O ∈ D.C.polarFamily) (hs : O ⊆ smallDomain D.C)
    (hc : StackCompatible O h (jointRange D)) :
    ∃ (A : Set (Fin q)) (B : Set (Fin (q+1))), (∀ k ∈ B, 0 < k.val ∧ k.val < q) ∧
      ∀ x ∈ O, (∀ i, h i x ∈ D.energies D.cap x ↔ i ∈ A) ∧
        ∀ k t, InBand h k x t → (t ∈ D.energies D.cap x ↔ k ∈ B) := by
  have hn := (polar_tests_original D.C).1.member_nonempty ho
  refine ⟨{i | stackSection O h i ⊆ jointRange D},{k | stackBand O h k ⊆ jointRange D},
    fun k hk ↦ interior_cut hn ?_ hk,?_⟩
  · intro x hx
    exact (range_bounded D x).subset (fun t ht ↦ (range_fiber D (hs hx) t).mp ht)
  intro x hx
  constructor
  · intro i
    rw [← range_fiber D (hs hx)]
    have he : concatenate x (singletonCoord (h i x)) ∈ stackSection O h i := ⟨x,hx,rfl⟩
    exact ⟨fun ha ↦ (hc.1 i).resolve_right (fun hd ↦ disjoint_left.mp hd he ha),
      fun h ↦ h he⟩
  · intro k t ht
    rw [← range_fiber D (hs hx)]
    have he : concatenate x (singletonCoord t) ∈ stackBand O h k := ⟨x,hx,t,ht,rfl⟩
    exact ⟨fun ha ↦ (hc.2 k).resolve_right (fun hd ↦ disjoint_left.mp hd he ha),
      fun h ↦ h he⟩

#print axioms cells
#print axioms included

end DefinableGradient.Bands.Components
