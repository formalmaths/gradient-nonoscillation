module

public import DefinableGradient.ReturnLegs
import Mathlib.Tactic.Linarith

/-! # Lemma 6.1 (lem:return-legs), the ordered family of excursions -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Return.First
open NormalChart Time Excursions

variable {u : ℝ → ℝ} {a b : ℝ} {p p' : ℝ × ℝ}

/-- Lemma 6.1 (lem:return-legs), the family in eq:legs-intervals. -/
def intervals (u : ℝ → ℝ) (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ p.1 < p.2 ∧
    u p.1 = 1 / 8 ∧ u p.2 = 1 / 8 ∧
    (∀ t ∈ Ioo p.1 p.2, 1 / 8 < u t) ∧ 1 ∈ u '' Ioo p.1 p.2}

#print axioms intervals

/-- Lemma 6.1 (lem:return-legs), compactness of the contact sets. -/
theorem compact_level (hc : ContinuousOn u (Icc a b)) (y : ℝ) :
    IsCompact {t ∈ Icc a b | u t = y} := by
  obtain ⟨C,hC,he⟩ := continuousOn_iff_isClosed.mp hc {y} isClosed_singleton
  change IsCompact (Icc a b ∩ u ⁻¹' {y})
  rw [inter_comm, he]
  exact isCompact_Icc.inter_left hC

#print axioms compact_level

/-- Lemma 6.1 (lem:return-legs), eq:legs-enclose. Take the last lower
contact before r and the first one after r. -/
theorem enclose (hc : ContinuousOn u (Icc a b)) (ha : u a < 1 / 8) (hb : u b < 1 / 8)
    {r : ℝ} (hr : r ∈ Icc a b) (hur : 1 ≤ u r) :
    ∃ p ∈ intervals u a b, r ∈ Ioo p.1 p.2 := by
  have hl : ContinuousOn u (Icc a r) := hc.mono (Icc_subset_Icc_right hr.2)
  have hh : ContinuousOn u (Icc r b) := hc.mono (Icc_subset_Icc_left hr.1)
  obtain ⟨s,hs⟩ := (compact_level hl (1/8)).exists_isGreatest
    (intermediate_value_Icc hr.1 hl (show 1 / 8 ∈ Icc (u a) (u r) from ⟨ha.le,by linarith⟩))
  obtain ⟨t,ht⟩ := (compact_level hh (1/8)).exists_isLeast
    (intermediate_value_Icc' hr.2 hh (show 1 / 8 ∈ Icc (u b) (u r) from ⟨hb.le,by linarith⟩))
  have hus : u s = 1 / 8 := hs.1.2
  have hut : u t = 1 / 8 := ht.1.2
  have hsr : s < r := hs.1.1.2.lt_of_ne (fun e ↦ by rw [e] at hus; linarith)
  have hrt : r < t := ht.1.1.1.lt_of_ne (fun e ↦ by rw [← e] at hut; linarith)
  have hst := hsr.trans hrt
  have has := hs.1.1.1
  have htb := ht.1.1.2
  refine ⟨(s,t), ⟨⟨has,hsr.le.trans hr.2⟩,⟨hr.1.trans hrt.le,htb⟩,
    hst,hus,hut,?_,?_⟩,hsr,hrt⟩
  · intro x hx
    change x ∈ Ioo s t at hx
    by_contra! hn
    rcases le_total x r with h | h
    · obtain ⟨z,hz,huz⟩ := intermediate_value_Icc h
        (hl.mono (Icc_subset_Icc_left (has.trans hx.1.le)))
        (show 1 / 8 ∈ Icc (u x) (u r) from ⟨hn,by linarith⟩)
      exact (hx.1.trans_le hz.1).not_ge
        (hs.2 ⟨⟨has.trans (hx.1.le.trans hz.1),hz.2⟩,huz⟩)
    · obtain ⟨z,hz,huz⟩ := intermediate_value_Icc' h
        (hh.mono (Icc_subset_Icc_right (hx.2.le.trans htb)))
        (show 1 / 8 ∈ Icc (u x) (u r) from ⟨hn,by linarith⟩)
      exact (hz.2.trans_lt hx.2).not_ge
        (ht.2 ⟨⟨hz.1,hz.2.trans (hx.2.le.trans htb)⟩,huz⟩)
  · obtain ⟨z,hz,huz⟩ := intermediate_value_Icc hsr.le
      (hl.mono (Icc_subset_Icc_left has)) (show 1 ∈ Icc (u s) (u r) from
        ⟨by linarith,hur⟩)
    exact ⟨z,⟨hz.1.lt_of_ne (fun e ↦ by rw [e] at hus; linarith), hz.2.trans_lt hrt⟩, huz⟩

#print axioms enclose

/-- Lemma 6.1 (lem:return-legs), disjoint interiors in left endpoint order. -/
theorem disjoint (hp : p ∈ intervals u a b) (hp' : p' ∈ intervals u a b)
    (h : p.1 < p'.1) : p.2 ≤ p'.1 := by
  by_contra! h'
  exact (hp.2.2.2.2.2.1 _ ⟨h,h'⟩).ne (hp'.2.2.2.1.symm)

#print axioms disjoint

/-- Lemma 6.1 (lem:return-legs), intervals with a common start coincide. -/
theorem equal_left (hp : p ∈ intervals u a b) (hp' : p' ∈ intervals u a b)
    (h : p.1 = p'.1) : p = p' := by
  refine Prod.ext h (le_antisymm ?_ ?_)
  · by_contra! he
    exact (hp.2.2.2.2.2.1 _ ⟨h ▸ hp'.2.2.1,he⟩).ne hp'.2.2.2.2.1.symm
  · by_contra! he
    exact (hp'.2.2.2.2.2.1 _ ⟨h ▸ hp.2.2.1,he⟩).ne hp.2.2.2.2.1.symm

#print axioms equal_left


/-- Lemma 6.1 (lem:return-legs), Heine–Cantor bounds each length below,
so the family of left endpoints is finite. -/
theorem finite_starts (hc : ContinuousOn u (Icc a b)) :
    (Prod.fst '' intervals u a b).Finite := by
  obtain ⟨ξ,hξ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) (7/8) (by norm_num)
  have len {p} (hp : p ∈ intervals u a b) : ξ ≤ p.2 - p.1 := by
    obtain ⟨t,ht,he⟩ := hp.2.2.2.2.2.2
    have htB : t ∈ Icc a b := ⟨hp.1.1.trans ht.1.le,ht.2.le.trans hp.2.1.2⟩
    have h : ξ ≤ dist t p.1 := by
      by_contra! h
      have he' := hmod _ htB _ hp.1 h
      rw [Real.dist_eq, he, hp.2.2.2.1] at he'
      norm_num at he'
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)] at h
    exact h.trans (sub_le_sub ht.2.le le_rfl)
  have sub : Prod.fst '' intervals u a b ⊆ Icc a b := by
    rintro _ ⟨_,hp,rfl⟩
    exact hp.1
  obtain ⟨S,hS,hf,hcov⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_Icc.totallyBounded.subset sub) ξ hξ
  refine hf.subset ?_
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨x,hx,hd⟩ := mem_iUnion₂.mp (hcov (mem_image_of_mem _ hp))
  obtain ⟨p',hp',rfl⟩ := hS hx
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hd
  rcases lt_trichotomy p.1 p'.1 with h | h | h
  · linarith [len hp, disjoint hp hp' h, hd.1]
  · rwa [h]
  · linarith [len hp', disjoint hp' hp h, hd.2]

#print axioms finite_starts

/-- Lemma 6.1 (lem:return-legs), eq:legs-visits supplies at least q
distinct excursions. Enumerate the finite set in eq:legs-order. -/
theorem enumerate (hc : ContinuousOn u (Icc a b)) (ha : u a < 1 / 8) (hb : u b < 1 / 8)
    {q : ℕ} (hq : 0 < q) (τ : Fin (2 * q + 1) → ℝ) (ho : StrictMono τ)
    (hB : ∀ i, τ i ∈ Icc a b)
    (hv : ∀ i : Fin (2 * q + 1), if i.val % 2 = 0 then u (τ i) < 1/16 else 2 < u (τ i)) :
    ∃ n : ℕ, q ≤ n + 1 ∧ ∃ f : Fin (n + 1) → ℝ × ℝ,
      (∀ i, f i ∈ intervals u a b) ∧ (∀ p ∈ intervals u a b, ∃ i, f i = p) ∧
      ∀ i j, i < j → (f i).2 ≤ (f j).1 := by
  classical
  let S := (finite_starts hc).toFinset
  have mem {x} : x ∈ S ↔ x ∈ Prod.fst '' intervals u a b := Set.Finite.mem_toFinset _
  let i₀ (i : Fin q) : Fin (2 * q + 1) := ⟨2 * i.val,by omega⟩
  let i₁ (i : Fin q) : Fin (2 * q + 1) := ⟨2 * i.val + 1,by omega⟩
  let i₂ (i : Fin q) : Fin (2 * q + 1) := ⟨2 * i.val + 2,by omega⟩
  have each (i : Fin q) : ∃ p ∈ intervals u a b,
      τ (i₀ i) < p.1 ∧ p.1 < τ (i₁ i) ∧ τ (i₁ i) < p.2 ∧ p.2 < τ (i₂ i) := by
    have h₀ := hv (i₀ i)
    have h₁ := hv (i₁ i)
    have h₂ := hv (i₂ i)
    rw [ite_eq_left (show (i₀ i).val % 2 = 0 from by dsimp [i₀]; omega)] at h₀
    rw [ite_eq_right (show (i₁ i).val % 2 ≠ 0 from by dsimp [i₁]; omega)] at h₁
    rw [ite_eq_left (show (i₂ i).val % 2 = 0 from by dsimp [i₂]; omega)] at h₂
    obtain ⟨p,hp,hl,hr⟩ := enclose hc ha hb (hB (i₁ i)) (by linarith)
    have h₀₁ : τ (i₀ i) < τ (i₁ i) := ho (by simp [i₀,i₁])
    have h₁₂ : τ (i₁ i) < τ (i₂ i) := ho (by simp [i₁,i₂])
    refine ⟨p,hp,?_,hl,hr,?_⟩
    · by_contra! he
      rcases he.eq_or_lt with h | h
      · rw [← h,hp.2.2.2.1] at h₀
        norm_num at h₀
      · linarith [hp.2.2.2.2.2.1 _ ⟨h,h₀₁.trans hr⟩]
    · by_contra! he
      rcases he.eq_or_lt with h | h
      · rw [h,hp.2.2.2.2.1] at h₂
        norm_num at h₂
      · linarith [hp.2.2.2.2.2.1 _ ⟨hl.trans h₁₂,h⟩]
  choose g hg hg' using each
  have mono : StrictMono (fun i ↦ (g i).1) := by
    intro i j hij
    have h : i₂ i ≤ i₀ j := by simp only [i₂,i₀,Fin.mk_le_mk]; omega
    exact (hg' i).2.1.trans (((hg' i).2.2.1.trans (hg' i).2.2.2).trans_le
      (ho.monotone h) |>.trans (hg' j).1)
  have hcard : q ≤ S.card := by
    let g' : Fin q → S := fun i ↦ ⟨(g i).1,mem.mpr ⟨g i,hg i,rfl⟩⟩
    have inj : Function.Injective g' := fun _ _ h ↦ mono.injective (congrArg Subtype.val h)
    simpa using Fintype.card_le_of_injective g' inj
  let n := S.card - 1
  have he : S.card = n + 1 := by dsimp [n]; omega
  let e : Fin (n + 1) ≃o S := S.orderIsoOfFin he
  have choosePair (i) : ∃ p ∈ intervals u a b, p.1 = (e i).val := mem.mp (e i).property
  choose f hf hfe using choosePair
  refine ⟨n,he ▸ hcard,f,hf,?_,?_⟩
  · intro p hp
    obtain ⟨i,hi⟩ := e.surjective ⟨p.1,mem.mpr ⟨p,hp,rfl⟩⟩
    exact ⟨i,equal_left (hf i) hp ((hfe i).trans (congrArg Subtype.val hi))⟩
  · intro i j hij
    apply disjoint (hf i) (hf j)
    rw [hfe,hfe]
    exact e.strictMono hij

#print axioms enumerate

end DefinableGradient.Return.First
