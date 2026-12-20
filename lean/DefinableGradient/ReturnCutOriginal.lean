module

public import DefinableGradient.ReturnCutStrips
import Mathlib.Tactic.Linarith

/-! # Lemma 6.7 (lem:return-cuts), simultaneous decisions on a compact set of radii -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.Cut
open OMinimal Formula Minimum MeasureTheory WithLp NormalChart Levels.BandCells ScalarCounts

variable {S : OMinimal} {m : ℕ+} {U 𝓣 W₁ W₂ I J A B R 𝓟}

/-- Lemma 6.7 (lem:return-cuts), definability of the forbidden fiber,
its interior, and the compact set left after removing the q neighborhoods. -/
theorem retained_def (H : CutsData S m U 𝓣 W₁ W₂ I J A B R 𝓟)
    (ζ : Point m) {q : ℕ} (l : Fin q → ℝ) (ε : ℝ) :
    let F := {u ∈ J | (ζ, u) ∈ A ∪ B}
    let N := ⋃ i, Ioo (l i - 3 * ε) (l i + 3 * ε)
    S.DefSet (singletonCoord '' (I \ (N ∪ interior F))) := by
  intro F N
  let e : ℝ ≃ₜ Point 1 :=
    { toFun := singletonCoord
      invFun := fun z ↦ z 0
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ PiLp.ext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl
      continuous_toFun := (show ContDiff ℝ 1 singletonCoord from
        contDiff_euclidean.mpr fun _ ↦ contDiff_id).continuous
      continuous_invFun := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0 }
  have hf : S.DefSet (e.symm ⁻¹' F) := by
    have hd : DefProduct S (A ∪ B) := by
      unfold DefProduct
      rw [image_union]
      have hd := S.defSet_pos (Nat.succ_pos m.val)
      exact (hd _).mpr (S.boolean (Nat.succ_pos _) ((hd _).mp H.defA) ((hd _).mp H.defB)).2.1
    have htuple : Tuple (fun x : Point 1 ↦ Cap.pair (ζ,x 0)) :=
      Tuple.cat (fun i ↦ Formula.const (ζ i)) (coord 0).single
    have hj : Convex ℝ J := by rw [H.outer]; exact convex_Icc _ _
    have hinj : Function.Injective (@Cap.pair m) := (splitHomeo m).injective
    exact iff_test (((coord 0).inSet S hj).conj (htuple.mem one_pos (Nat.succ_pos _) hd))
      (Q := fun x : Point 1 ↦ x 0 ∈ F) (fun _ ↦ and_congr_right fun _ ↦ hinj.mem_set_image)
  have hint : S.DefSet (e.symm ⁻¹' interior F) := by
    rw [e.symm.preimage_interior]
    exact S.interior_def hf
  have hN : Test S (fun x : Point 1 ↦ x 0 ∉ N) := by
    apply iff_test (Test.all _ fun i : Fin q ↦
      ((coord (0 : Fin 1)).inSet S (convex_Ioo (l i - 3 * ε) (l i + 3 * ε))).neg)
    intro x
    simp [N]
  have hi : Convex ℝ I := by rw [H.inner]; exact convex_Icc _ _
  change S.DefSet (e '' (I \ (N ∪ interior F)))
  rw [e.image_eq_preimage_symm]
  have ht : Test S (fun x ↦ x ∈ e.symm ⁻¹' interior F) := hint
  exact iff_test (((coord 0).inSet S hi).conj (hN.conj ht.neg))
    (Q := fun x ↦ x ∈ e.symm ⁻¹' (I \ (N ∪ interior F)))
    (fun _ ↦ and_congr_right fun _ ↦ not_or.symm)

#print axioms retained_def

/-- Lemma 6.7 (lem:return-cuts), each retained u lies strictly between
two adjacent sections over the reference point ζ. -/
theorem between {q : ℕ+} (a l : Point q) {ε u : ℝ}
    (hε : 0 < ε) (hu : u ∈ Icc (3 / 5 : ℝ) (9 / 10))
    (ho : StrictMono a.ofLp) (ha : a ⟨0, q.pos⟩ = 1 / 2)
    (hb : a ⟨q.val - 1, Nat.sub_lt q.pos Nat.one_pos⟩ = 1)
    (hc : ∀ i, |a i - l i| ≤ ε) (hd : ∀ i, 3 * ε ≤ |u - l i|) :
    ∃ i j : Fin q, i.val + 1 = j.val ∧ u ∈ Ioo (a i) (a j) := by
  let f := fun i : Fin q ↦ fun _ : Point q ↦ a i
  rcases section_or_cut (h := f) a u ho with ⟨i,hi⟩|⟨k,hl,hr⟩
  · change u = a i at hi
    rw [hi] at hd
    linarith [hc i,hd i]
  have hpos : 0 < k.val := by
    by_contra! he
    have h : u < a ⟨0, q.pos⟩ := hr _ he
    linarith [hu.1]
  have hend : k.val < q.val := by
    by_contra! he
    have h : a ⟨q.val - 1, Nat.sub_lt q.pos Nat.one_pos⟩ < u :=
      hl _ (lt_of_lt_of_le (Nat.sub_lt q.pos Nat.one_pos) he)
    linarith [hu.2]
  let i : Fin q := ⟨k.val - 1,by omega⟩
  let j : Fin q := ⟨k.val,hend⟩
  exact ⟨i,j,Nat.sub_add_cancel hpos,hl i (Nat.sub_lt hpos Nat.one_pos),hr j le_rfl⟩

#print axioms between

end DefinableGradient.Return.Cut

namespace DefinableGradient.Return
open OMinimal MeasureTheory

/-- Lemma 6.7 (lem:return-cuts), eq:cuts-common. Simultaneous decisions
on a set of radii by the manuscript's common-strip argument. -/
theorem return_cuts_original : ReturnCutsStatement := by
  intro S m U 𝓣 W₁ W₂ I J A B R 𝓟 H
  obtain ⟨O,hO,_,hs,q,α,hq,hd,_,ho,hb,hstrips⟩ := Cut.strips H
  let ε : ℝ := (200 * (q.val : ℝ))⁻¹
  have hε : 0 < ε := by
    have hq' := q.pos
    unfold ε
    positivity
  obtain ⟨l,V,hV,hopen,hsub,hα,hR⟩ := Cut.limits H hO hs hd hb hε
  obtain ⟨ζ,hζ⟩ := H.family.member_nonempty hV
  let F := {u ∈ J | (ζ, u) ∈ A ∪ B}
  let N := ⋃ i, Ioo (l i - 3 * ε) (l i + 3 * ε)
  let D := I \ (N ∪ interior F)
  have hlen : volume F ≤ ENNReal.ofReal (2 / 25) := forbidden_length H ζ (hs (hsub hζ))
  have hc : IsCompact D ∧ ENNReal.ofReal (19 / 100) ≤ volume D ∧
      ENNReal.ofReal (3 / 20) < volume D := by
    unfold D
    rw [H.inner]
    exact compact_cuts hq l.ofLp F hlen
  refine ⟨V,hV,hopen,hsub.trans hs,D,sdiff_subset,hc.1,
    Cut.retained_def H ζ l.ofLp ε,hc.2.2,?_⟩
  intro ξ hξ ξ' hξ' c hc' u hu
  have hsep (i : Fin q) : 3 * ε ≤ |u - l i| := by
    by_contra! h
    obtain ⟨hl,hr⟩ := abs_lt.mp h
    exact hu.2 (Or.inl (mem_iUnion.mpr ⟨i,show u ∈ Ioo (l i - 3 * ε) (l i + 3 * ε)
      from ⟨by linarith,by linarith⟩⟩))
  have hu' := hu.1
  rw [H.inner] at hu'
  obtain ⟨hm,h₀,h₁⟩ := ho ζ (hsub hζ)
  obtain ⟨i,j,hij,hi⟩ := Cut.between (α ζ) l hε hu' hm h₀ h₁ (hα ζ hζ) hsep
  have hJ : Ioo (α ζ i) (α ζ j) ⊆ J := by
    rw [H.outer]
    exact Ioo_subset_Icc_self.trans
      (Icc_subset_Icc (hb ζ (hsub hζ) i).1 (hb ζ (hsub hζ) j).2)
  apply strip_decisions A B 𝓟 V (fun x ↦ α x i) (fun x ↦ α x j) J R ζ hζ u ε hε hi hJ
    (fun h ↦ hu.2 (Or.inr h)) _ _ ξ hξ ξ' hξ' c hc'
  · intro z hz x hx
    exact cuts_margin ε u _ _ _ _ _ _ _ hε hi (hα ζ hζ i) (hα ζ hζ j)
      (hα z hz i) (hα z hz j) (hsep i) (hsep j) (hR x hx u hu.1)
  · exact fun P hP x hx y hy ↦ hstrips i j hij P hP x (hsub hx) y (hsub hy)

#print axioms return_cuts_original

end DefinableGradient.Return
