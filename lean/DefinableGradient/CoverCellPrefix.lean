module

public import DefinableGradient.CoverAssembly
public import DefinableGradient.CoverCell

/-! # Prefix inequalities on all standard L-regular cells -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Cover

variable {m r : ℕ} {E : Set (Point m)} {F : Finset (Fin m)} {K : ℝ}

/-- Lemma 2.37 (pre:cover), prefix inequalities for the inherited coordinates. -/
theorem PrefixBound.inherit_coord (h : PrefixBound E F K)
    {x y : Point m} (hx : x ∈ E) (hy : y ∈ E) (u v : ℝ) (i : Fin m)
    (hi : i.castSucc ∉ F.map Fin.castSuccEmb) :
    let z := concatenate x (singletonCoord u)
    let w := concatenate y (singletonCoord v)
    |z i.castSucc - w i.castSucc| ≤ K *
      ‖toLp 2 (fun t : Fin i.val ↦ (z - w) (t.castLE i.castSucc.isLt.le))‖ := by
  intro z w
  have hzi (j : Fin m) : z j.castSucc = x j := Fin.append_left _ _ j
  have hwi (j : Fin m) : w j.castSucc = y j := Fin.append_left _ _ j
  have he (t : Fin i.val) : (z - w) (t.castLE i.castSucc.isLt.le) =
      (x - y) (t.castLE i.isLt.le) := by
    change z (t.castLE i.isLt.le).castSucc - w (t.castLE i.isLt.le).castSucc = _
    rw [hzi,hwi]
    rfl
  rw [hzi,hwi,funext he]
  exact h _ hx _ hy i fun hi' ↦ hi (Finset.mem_map.mpr ⟨i,hi',rfl⟩)

/-- Lemma 2.37 (pre:cover), graph steps introduce no new free coordinates. -/
theorem PrefixBound.graph (h : PrefixBound E F K) {f : Point m → ℝ} {C : ℝ}
    (hc : ∀ x ∈ E, ∀ y ∈ E, |f x - f y| ≤ C * ‖x - y‖) :
    PrefixBound ((fun x ↦ concatenate x (singletonCoord (f x))) '' E)
      (F.map Fin.castSuccEmb) (max K C) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ i
  induction i using Fin.lastCases with
  | cast i =>
    intro hi
    exact (h.inherit_coord hx hy (f x) (f y) i hi).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  | last =>
    intro _
    let z := concatenate x (singletonCoord (f x))
    let w := concatenate y (singletonCoord (f y))
    have hz : z (Fin.last m) = f x := Fin.append_right _ (singletonCoord (f x)).ofLp 0
    have hw : w (Fin.last m) = f y := Fin.append_right _ (singletonCoord (f y)).ofLp 0
    have he : toLp 2 (fun t : Fin m ↦ (z-w) (t.castLE (Nat.le_succ m))) = x - y := by
      ext t
      exact congrArg₂ (· - ·)
        (show z t.castSucc = x t from Fin.append_left _ _ t)
        (show w t.castSucc = y t from Fin.append_left _ _ t)
    change |z (Fin.last m) - w (Fin.last m)| ≤ max K C *
      ‖toLp 2 (fun t : Fin m ↦ (z-w) (t.castLE (Nat.le_succ m)))‖
    rw [hz,hw,he]
    exact (hc _ hx _ hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Lemma 2.37 (pre:cover), band steps introduce a single free coordinate. -/
theorem PrefixBound.band (h : PrefixBound E F K) (I : Point m → Set ℝ) :
    PrefixBound {z : Point (m + 1) | ∃ x ∈ E, ∃ t ∈ I x, z = concatenate x (singletonCoord t)}
      (insert (Fin.last m) (F.map Fin.castSuccEmb)) K := by
  rintro _ ⟨x,hx,u,_,rfl⟩ _ ⟨y,hy,v,_,rfl⟩ i
  induction i using Fin.lastCases with
  | last => exact fun hi ↦ (hi (Finset.mem_insert_self _ _)).elim
  | cast i =>
    intro hi
    exact h.inherit_coord hx hy u v i fun h' ↦ hi (Finset.mem_insert_of_mem h')

/-- Lemma 2.37 (pre:cover), eq:graph-prefix by induction on the number
of ambient coordinates. This route avoids simultaneous arc selection. -/
theorem Cell.bounds (h : Cell E r) :
    ∃ (F : Finset (Fin m)) (K : ℝ), F.card ≤ r ∧ 0 ≤ K ∧ PrefixBound E F K := by
  induction h with
  | point => exact ⟨∅,0,by simp,le_rfl,fun _ _ _ _ i ↦ Fin.elim0 i⟩
  | graph base hf ih =>
    obtain ⟨F,K,hf',hk,hb⟩ := ih
    obtain ⟨L,hl,hd⟩ := hf.local_bound
    obtain ⟨C,_,hc⟩ := base.patch_control.2 L hl
    exact ⟨_,_,by simpa using hf',hk.trans (le_max_left _ _),hb.graph (hc _ hd)⟩
  | @band m r E I _ _ ih =>
    obtain ⟨F,K,hf,hk,hb⟩ := ih
    refine ⟨_,_,?_,hk,hb.band I⟩
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simpa using hf))

#print axioms PrefixBound.inherit_coord
#print axioms PrefixBound.graph
#print axioms PrefixBound.band
#print axioms Cell.bounds

end DefinableGradient.Cover
