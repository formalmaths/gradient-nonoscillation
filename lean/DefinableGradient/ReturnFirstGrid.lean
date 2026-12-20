module

public import DefinableGradient.ReturnFirstWork
import Mathlib.Tactic.Linarith

/-! # Lemma 6.1 (lem:return-legs), work separation and the two grid cuts -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.First
open NormalChart Time Excursions

variable {G D : Set ℝ} {u : ℝ → ℝ} {l : ℕ+} {α : Point l} {m : ℕ}
    {c : ℝ → Point m} {w : Point m × ℝ → ℝ} {W : Set (Point m)}
    {h : Point m → Point l} {e : ℝ → ℝ} {S : OMinimal}

/-- Lemma 6.1 (lem:return-legs), nonemptiness of eq:legs-tests for
the pair of grid coordinates p. -/
def test (G : Set ℝ) (u e : ℝ → ℝ) (c : ℝ → Point m) (h : Point m → Point l)
    (p : Fin l × Fin l) (D : Set ℝ) : Prop :=
  let H := G ∩ u ⁻¹' Icc (3 / 8) 1
  ∃ t₁ t₂ t₃ t₄, times G u t₁ t₂ t₃ t₄ ∧ Icc t₁ t₄ ⊆ D ∧
    (∀ s ∈ Icc t₁ t₂ ∩ H, e s < h (c s) p.1) ∧
    (∀ s ∈ Icc t₃ t₄ ∩ H, h (c s) p.2 < e s)

#print axioms test

/-- Lemma 6.1 (lem:return-legs), eq:legs-cuts. The minimal index
above a target overshoots it by at most one grid spacing. -/
theorem cut (hstep : ∀ i j : Fin l, i.val + 1 = j.val → α j - α i ∈ Icc 0 (1/8192))
    (r : ℝ) (h₀ : α ⟨0,l.pos⟩ < r)
    (h₁ : r ≤ α ⟨l.val-1,Nat.sub_lt l.pos Nat.one_pos⟩) :
    ∃ i : Fin l, α i ∈ Icc r (r + 1/8192) := by
  let E := {i : Fin l | r ≤ α i}
  obtain ⟨i,hi⟩ := (Set.toFinite E).isCompact.exists_isLeast ⟨_,h₁⟩
  have hp : 0 < i.val := by
    by_contra! h
    have he : i = ⟨0,l.pos⟩ := Fin.ext (Nat.eq_zero_of_le_zero h)
    exact h₀.not_ge (he ▸ (show r ≤ α i from hi.1))
  let j : Fin l := ⟨i.val - 1,by omega⟩
  have hj : j < i := by change i.val - 1 < i.val; omega
  have hh : α j < r := lt_of_not_ge (fun h ↦ hj.not_ge (hi.2 h))
  have hs := (hstep j i (Nat.sub_add_cancel hp)).2
  exact ⟨i,hi.1,by linarith⟩

#print axioms cut

/-- Lemma 6.1 (lem:return-legs), eq:legs-side. The initial quarter
contact fixes the work level on both legs. -/
theorem sides {v : ℝ → ℝ} {t₁ t₂ t₃ t₄ : ℝ}
    (htoll : ∀ s ∈ G ∩ u ⁻¹' Icc 0 1, ∀ t ∈ G ∩ u ⁻¹' Icc 0 1,
      s ≤ t → Icc s t ⊆ G ∩ u ⁻¹' Icc 0 1 →
      v t - v s ≤ 1 / 512 - (16 : ℝ)⁻¹ * Metric.diam (u '' Icc s t))
    (hX : times G u t₁ t₂ t₃ t₄) (hpos : v t₁ < v t₄) :
    (∀ s ∈ Icc t₁ t₂, 3/8 ≤ u s → v s ≤ v t₁ - 48 * (1/8192)) ∧
    (∀ s ∈ Icc t₃ t₄, 3/8 ≤ u s → v t₁ + 48 * (1/8192) ≤ v s) := by
  obtain ⟨_,_,_,_,_,_,_,_,h₁,h₄,_,_,hlegs⟩ := hX
  constructor
  · intro s hs hu
    have hL : Icc t₁ s ⊆ G ∩ u ⁻¹' Icc 0 1 :=
      (Icc_subset_Icc_right hs.2).trans (subset_union_left.trans hlegs)
    have he := loss htoll hL (right_mem_Icc.mpr hs.1) (left_mem_Icc.mpr hs.1) (by linarith)
    linarith
  · intro s hs hu
    have hL : Icc s t₄ ⊆ G ∩ u ⁻¹' Icc 0 1 :=
      (Icc_subset_Icc_left hs.1).trans (subset_union_right.trans hlegs)
    have he := loss htoll hL (left_mem_Icc.mpr hs.2) (right_mem_Icc.mpr hs.2) (by linarith)
    linarith

#print axioms sides

/-- Lemma 6.1 (lem:return-legs), eq:legs-grid, eq:legs-cuts and
eq:legs-tests. Select the two minima around the work level and apply
monotonicity separately on the incoming and outgoing legs. -/
theorem pair (hc : MapsTo c (G ∩ u ⁻¹' Icc 0 1) W)
    (hm : ∀ y ∈ W, Monotone (fun E ↦ w (y, E)))
    (hg : WorkGrid S W w l α h)
    (htoll : ∀ s ∈ G ∩ u ⁻¹' Icc 0 1, ∀ t ∈ G ∩ u ⁻¹' Icc 0 1,
      s ≤ t → Icc s t ⊆ G ∩ u ⁻¹' Icc 0 1 →
      w (c t, e t) - w (c s, e s) ≤ 1 / 512 - (16 : ℝ)⁻¹ * Metric.diam (u '' Icc s t))
    {t₁ t₂ t₃ t₄ : ℝ} (hX : times G u t₁ t₂ t₃ t₄) (hD : Icc t₁ t₄ ⊆ D)
    (hpos : w (c t₁, e t₁) < w (c t₄, e t₄)) :
    ∃ p : Fin l × Fin l, 63 * (1/8192) ≤ α p.2 - α p.1 ∧ test G u e c h p D := by
  let v := fun s ↦ w (c s, e s)
  obtain ⟨hleft,hright⟩ := sides (v := v) htoll hX hpos
  have ht := hX
  obtain ⟨_,h₂,h₃,_,h₁₂,_,h₃₄,_,_,_,hu₂,hu₃,hlegs⟩ := ht
  have hl := hleft t₂ (right_mem_Icc.mpr h₁₂.le) (by rw [hu₂]; norm_num)
  have hr := hright t₃ (left_mem_Icc.mpr h₃₄.le) (by rw [hu₃]; norm_num)
  let first : Fin l := ⟨0,l.pos⟩
  let last : Fin l := ⟨l.val-1,Nat.sub_lt l.pos Nat.one_pos⟩
  have hlo : α first - 1/8192 ≤ v t₂ := (hg.2.2.2 _ (hc h₂) first (e t₂)).2.1
  have hhi : v t₃ ≤ α last + 1/8192 := (hg.2.2.2 _ (hc h₃) last (e t₃)).2.2
  have hfirst : α first ≤ v t₁ - 47 * (1/8192) := by linarith
  have hlast : v t₁ + 47 * (1/8192) ≤ α last := by linarith
  obtain ⟨i,hil,hih⟩ := cut hg.2.2.1 (v t₁ - 32 * (1/8192))
    (show α first < _ from by linarith) (show _ ≤ α last from by linarith)
  obtain ⟨j,hjl,hjh⟩ := cut hg.2.2.1 (v t₁ + 32 * (1/8192))
    (show α first < _ from by linarith) (show _ ≤ α last from by linarith)
  refine ⟨(i,j),show 63 * (1/8192) ≤ α j - α i from by linarith,
    t₁,t₂,t₃,t₄,hX,hD,?_,?_⟩
  · intro s hs
    have hW := hc (hlegs (Or.inl hs.1))
    have hs' := hleft s hs.1 hs.2.2.1
    have hw := (abs_le.mp (hg.2.2.2 _ hW i (e s)).1).1
    apply lt_of_not_ge
    intro h'
    have he : w (c s, h (c s) i) ≤ v s := hm _ hW h'
    linarith
  · intro s hs
    have hW := hc (hlegs (Or.inr hs.1))
    have hs' := hright s hs.1 hs.2.2.1
    have hw := (abs_le.mp (hg.2.2.2 _ hW j (e s)).1).2
    apply lt_of_not_ge
    intro h'
    have he : v s ≤ w (c s, h (c s) j) := hm _ hW h'
    linarith

#print axioms pair

end DefinableGradient.Return.First
