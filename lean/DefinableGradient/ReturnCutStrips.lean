module

public import DefinableGradient.ReturnCutStack
import Mathlib.Tactic.Linarith

/-! # Lemma 6.7 (lem:return-cuts), ordered endpoints, compatible strips and convergence -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.Cut
open OMinimal Formula Minimum MeasureTheory WithLp NormalChart Levels.BandCells ScalarCounts

variable {S : OMinimal} {m : ℕ+} {U 𝓣 W₁ W₂ I J A B R 𝓟}

/-- Lemma 6.7 (lem:return-cuts), eq:cuts-order and eq:cuts-strips.
Keep precisely the consecutive sections between the two endpoints. -/
theorem strips (H : CutsData S m U 𝓣 W₁ W₂ I J A B R 𝓟) :
    ∃ O ∈ 𝓣, IsOpen O ∧ O ⊆ W₁ ∩ W₂ ∧
    ∃ (q : ℕ+) (α : Point m → Point q), 2 ≤ q.val ∧
      S.DefMap O α ∧ ContinuousOn α O ∧
      (∀ x ∈ O, StrictMono (α x).ofLp ∧ α x ⟨0,q.pos⟩ = 1 / 2 ∧
        α x ⟨q.val - 1,Nat.sub_lt q.pos Nat.one_pos⟩ = 1) ∧
      (∀ x ∈ O, ∀ k, α x k ∈ Icc (1 / 2 : ℝ) 1) ∧
      ∀ i j : Fin q, i.val + 1 = j.val → ∀ P ∈ 𝓟 ∪ {A, B},
        ∀ x ∈ O, ∀ y ∈ O, ∀ u ∈ Ioo (α x i) (α x j), ∀ v ∈ Ioo (α y i) (α y j),
          ((x, u) ∈ P ↔ (y, v) ∈ P) := by
  obtain ⟨O,hO,ho,hsub,p,f,hf,hc,hm,ht,i,j,hij,hi,hj⟩ := stack H
  let q : ℕ+ := ⟨j.val - i.val + 1, Nat.succ_pos _⟩
  let g (k : Fin q) : Fin p := ⟨i.val + k.val,by
    have hk : k.val < j.val - i.val + 1 := k.isLt
    omega⟩
  let α : Point m → Point q := fun x ↦ toLp 2 (fun k ↦ f (g k) x)
  have hq : 2 ≤ q.val := by dsimp [q]; omega
  have hα : S.DefMap O α := array_def m.pos (H.family.members O hO).2
    (fun k ↦ scalar_on_base (hf (g k)) (H.family.members O hO).2)
  have hreg : ContDiffOn ℝ 2 α O := contDiffOn_euclidean.mpr (fun k ↦ hc (g k))
  let l : Fin q := ⟨0,q.pos⟩
  let r : Fin q := ⟨q.val - 1,Nat.sub_lt q.pos Nat.one_pos⟩
  have hgl : g l = i := Fin.ext (Nat.add_zero _)
  have hgr : g r = j := Fin.ext (by dsimp [g,r,q]; omega)
  have order (x) (hx : x ∈ O) : StrictMono (α x).ofLp ∧ α x l = 1 / 2 ∧ α x r = 1 := by
    refine ⟨fun k t h ↦ hm x hx (show g k < g t from Nat.add_lt_add_left h i.val),?_,?_⟩
    · change f (g l) x = _
      rw [hgl,hi x hx]
    · change f (g r) x = _
      rw [hgr,hj x hx]
  refine ⟨O,hO,ho,hsub,q,α,hq,hα,hreg.continuousOn,order,?_,?_⟩
  · intro x hx k
    obtain ⟨h,h₀,h₁⟩ := order x hx
    exact ⟨h₀ ▸ h.monotone (show l ≤ k from Nat.zero_le _),
      h₁ ▸ h.monotone (show k ≤ r from Nat.le_sub_one_of_lt k.isLt)⟩
  · intro a b hab P hP x hx y hy u hu v hv
    let k : Fin (p + 1) := (g b).castSucc
    have hgap : (g a).val + 1 = k.val := by dsimp [k,g]; omega
    have band (z) (hz : z ∈ O) (t) (h : t ∈ Ioo (α z a) (α z b)) :
        Cap.pair (z,t) ∈ stackBand O f k := by
      refine ⟨z,hz,t,⟨?_,?_⟩,rfl⟩
      · intro c he
        rw [show c = g a from Fin.ext (by omega)]
        exact h.1
      · intro c he
        rw [show c = g b from Fin.ext he]
        exact h.2
    have inj : Function.Injective (@Cap.pair m) := (splitHomeo m).injective
    rcases (ht P hP).2 k with h|h
    · exact iff_of_true (inj.mem_set_image.mp (h (band x hx u hu)))
        (inj.mem_set_image.mp (h (band y hy v hv)))
    · exact iff_of_false (fun he ↦ disjoint_left.mp h (band x hx u hu) (mem_image_of_mem _ he))
        (fun he ↦ disjoint_left.mp h (band y hy v hv) (mem_image_of_mem _ he))

#print axioms strips

/-- Lemma 6.7 (lem:return-cuts), eq:cuts-limits. Apply Lemma 3.5 to the
bounded tuple of heights and intersect with the uniform radius restriction. -/
theorem limits (H : CutsData S m U 𝓣 W₁ W₂ I J A B R 𝓟)
    {O} (hO : O ∈ 𝓣) (hs : O ⊆ W₁ ∩ W₂) {q : ℕ+} {α : Point m → Point q}
    (hd : S.DefMap O α) (hb : ∀ x ∈ O, ∀ k, α x k ∈ Icc (1 / 2 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l : Point q, ∃ V ∈ 𝓣, IsOpen V ∧ V ⊆ O ∧
      (∀ x ∈ V, ∀ i, |α x i - l i| ≤ ε) ∧
      ∀ x ∈ V, ∀ u ∈ I, |R (x, u) - u| ≤ ε := by
  have bounded : Bornology.IsBounded (α '' O) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨Real.sqrt q.val,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    apply Real.le_sqrt_of_sq_le
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin q, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs,sq_abs]
        obtain ⟨hl,hr⟩ := hb x hx i
        nlinarith
      _ = _ := by simp
  obtain ⟨l,hl⟩ := H.family.convergence hO α bounded hd
  obtain ⟨D,hD,hd'⟩ := hl ε hε
  obtain ⟨K,hK,hk⟩ := H.uniform ε hε
  let V := interior (O ∩ (D ∩ K))
  have hv := H.family.interior_mem (H.family.inter_mem hO (H.family.inter_mem hD hK))
  have sub : V ⊆ O ∩ (D ∩ K) := interior_subset
  refine ⟨l,V,hv,isOpen_interior,sub.trans inter_subset_left,?_,?_⟩
  · intro x hx i
    have he := hd' x (sub hx).1 (sub hx).2.1
    rw [mul_one] at he
    exact (PiLp.norm_apply_le (α x - l) i).trans he
  · exact fun x hx u hu ↦ hk x (hs (sub hx).1).2 u hu (sub hx).2.2

#print axioms limits

end DefinableGradient.Return.Cut
