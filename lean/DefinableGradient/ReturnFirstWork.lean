module

public import DefinableGradient.ReturnFirstContacts
import Mathlib.Tactic.Linarith

/-! # Lemma 6.1 (lem:return-legs), work losses in the gaps -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.First
open NormalChart Time Excursions

variable {G D : Set ℝ} {u w : ℝ → ℝ} {a b m : ℝ} {n q : ℕ}

/-- Lemma 6.1 (lem:return-legs), eq:legs-toll with a witnessed
oscillation of at least 1/8. -/
theorem loss (htoll : ∀ s ∈ G ∩ u ⁻¹' Icc 0 1, ∀ t ∈ G ∩ u ⁻¹' Icc 0 1,
    s ≤ t → Icc s t ⊆ G ∩ u ⁻¹' Icc 0 1 →
    w t - w s ≤ 1 / 512 - (16 : ℝ)⁻¹ * Metric.diam (u '' Icc s t))
    {s t x y : ℝ} (hL : Icc s t ⊆ G ∩ u ⁻¹' Icc 0 1)
    (hx : x ∈ Icc s t) (hy : y ∈ Icc s t) (he : 1 / 8 ≤ u x - u y) :
    w t - w s ≤ -48 * (1 / 8192) := by
  have hb : Bornology.IsBounded (u '' Icc s t) :=
    isCompact_Icc.isBounded.subset (show MapsTo u (Icc s t) (Icc 0 1) from
      fun _ h ↦ (hL h).2).image_subset
  have hd := Metric.dist_le_diam_of_mem hb (mem_image_of_mem u hx) (mem_image_of_mem u hy)
  rw [Real.dist_eq,abs_of_nonneg (show 0 ≤ u x - u y from by linarith)] at hd
  have hst := hx.1.trans hx.2
  have ht := htoll s (hL (left_mem_Icc.mpr hst)) t (hL (right_mem_Icc.mpr hst)) hst hL
  linarith

#print axioms loss

/-- Lemma 6.1 (lem:return-legs), no missed unit contact between
successive members of the enumeration in eq:legs-order. -/
theorem gap (hc : ContinuousOn u (Icc a b)) (ha : u a < 1 / 8) (hb : u b < 1 / 8)
    (hB : Icc a b ⊆ D ∩ G) (hn : ∀ t ∈ G, 0 ≤ u t)
    (f : Fin (n + 1) → ℝ × ℝ) (hf : ∀ i, f i ∈ intervals u a b)
    (hall : ∀ p ∈ intervals u a b, ∃ i, f i = p)
    (ho : ∀ i j, i < j → (f i).2 ≤ (f j).1)
    (i : Fin n) : Icc (f i.castSucc).2 (f i.succ).1 ⊆ G ∩ u ⁻¹' Ico 0 1 := by
  intro x hx
  have hxB : x ∈ Icc a b := ⟨(hf i.castSucc).2.1.1.trans hx.1,hx.2.trans (hf i.succ).1.2⟩
  have hg := (hB hxB).2
  refine ⟨hg,hn _ hg,?_⟩
  by_contra! he
  obtain ⟨p,hp,hr⟩ := enclose hc ha hb hxB he
  obtain ⟨j,rfl⟩ := hall p hp
  rcases lt_trichotomy j i.castSucc with h | h | h
  · exact hr.2.not_ge ((ho _ _ h).trans ((hf i.castSucc).2.2.1.le.trans hx.1))
  · exact hr.2.not_ge (h.symm ▸ hx.1)
  rcases (show i.succ ≤ j from h).eq_or_lt with h' | h'
  · exact hr.1.not_ge (h' ▸ hx.2)
  · exact hr.1.not_ge (hx.2.trans ((hf i.succ).2.2.1.le.trans (ho _ _ h')))

#print axioms gap

/-- Lemma 6.1 (lem:return-legs), eq:legs-sum. Telescoping in the
ordered family forces a strictly positive work gain on one member. -/
theorem gain (hq : 2 * m < 48 * ((q : ℝ) - 1) * (1 / 8192)) (hqn : q ≤ n + 1)
    (x y : Fin (n + 1) → ℝ) (hx : ∀ i, |x i| ≤ m) (hy : ∀ i, |y i| ≤ m)
    (hl : ∀ i : Fin n, x i.succ - y i.castSucc ≤ -48 * (1 / 8192)) :
    ∃ i, x i < y i := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hl i)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hpos : 0 < y (Fin.last n) - x 0 + 48 * (n : ℝ) * (1 / 8192) := by
    have h : (q : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hqn
    linarith [(abs_le.mp (hx 0)).2,(abs_le.mp (hy (Fin.last n))).1]
  have htotal : y (Fin.last n) - x 0 + 48 * (n : ℝ) * (1 / 8192) ≤
      ∑ i, (y i - x i) := by
    rw [Finset.sum_sub_distrib,Fin.sum_univ_castSucc y,Fin.sum_univ_succ x]
    linarith
  by_contra! he
  exact (hpos.trans_le htotal).not_ge (Finset.sum_nonpos (fun i _ ↦ sub_nonpos.mpr (he i)))

#print axioms gain

/-- Lemma 6.1 (lem:return-legs), eq:legs-gap through eq:legs-sum.
Apply the diameter estimate in every intervening gap and select the
quartet whose work gain is positive. -/
theorem select (hc : ContinuousOn u (Icc a b)) (ha : u a < 1 / 8) (hb : u b < 1 / 8)
    (hB : Icc a b ⊆ D ∩ G) (hn : ∀ t ∈ G, 0 ≤ u t)
    (hq : 0 < q) (hqm : 2 * m < 48 * ((q : ℝ) - 1) * (1 / 8192))
    (τ : Fin (2 * q + 1) → ℝ) (ho : StrictMono τ) (hτ : ∀ i, τ i ∈ Icc a b)
    (hv : ∀ i : Fin (2 * q + 1), if i.val % 2 = 0 then u (τ i) < 1/16 else 2 < u (τ i))
    (hw : ∀ t ∈ G ∩ u ⁻¹' Icc 0 1, |w t| ≤ m)
    (htoll : ∀ s ∈ G ∩ u ⁻¹' Icc 0 1, ∀ t ∈ G ∩ u ⁻¹' Icc 0 1,
      s ≤ t → Icc s t ⊆ G ∩ u ⁻¹' Icc 0 1 →
      w t - w s ≤ 1 / 512 - (16 : ℝ)⁻¹ * Metric.diam (u '' Icc s t)) :
    ∃ t₁ t₂ t₃ t₄, times G u t₁ t₂ t₃ t₄ ∧ Icc t₁ t₄ ⊆ D ∧ w t₁ < w t₄ := by
  obtain ⟨l,hl,f,hf,hall,hord⟩ := enumerate hc ha hb hq τ ho hτ hv
  choose x y z r hX hD hx hr hxl hrl using fun i ↦ contacts hc hB hn (hf i)
  have hg (i : Fin l) : w (x i.succ) - w (r i.castSucc) ≤ -48 * (1 / 8192) := by
    have hg' := gap hc ha hb hB hn f hf hall hord i
    have ho' := hord i.castSucc i.succ Fin.castSucc_lt_succ
    have hs : Icc (r i.castSucc) (x i.succ) ⊆ G ∩ u ⁻¹' Icc 0 1 := by
      intro t ht
      rcases le_total t (f i.castSucc).2 with h|h
      · exact hrl _ ⟨ht.1,h⟩
      rcases le_total (f i.succ).1 t with h'|h'
      · exact hxl _ ⟨h',ht.2⟩
      obtain ⟨hG,h₀,h₁⟩ := hg' (show t ∈ Icc _ _ from ⟨h,h'⟩)
      exact ⟨hG,h₀,h₁.le⟩
    have hυ : (f i.castSucc).2 ∈ Icc (r i.castSucc) (x i.succ) :=
      ⟨hr _,ho'.trans (hx _)⟩
    have h₄ := (hX i.castSucc).2.2.2.2.2.2.2.2.2.1
    apply loss htoll hs (left_mem_Icc.mpr (hυ.1.trans hυ.2)) hυ
    rw [h₄,(hf i.castSucc).2.2.2.2.1]
    norm_num
  obtain ⟨i,hi⟩ := gain hqm hl (fun i ↦ w (x i)) (fun i ↦ w (r i))
    (fun i ↦ hw _ (hX i).1) (fun i ↦ hw _ (hX i).2.2.2.1) hg
  exact ⟨x i,y i,z i,r i,hX i,hD i,hi⟩

#print axioms select

end DefinableGradient.Return.First
