module

public import DefinableGradient.ScalarStackCells

/-! # Reading the signs of an ordered cylindrical decomposition -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.ScalarCounts

variable {m p : ℕ} {U : Set (Point m)} {h : Fin p → Point m → ℝ} {A : Set (Point (m + 1))}

/-- Lemma 2.39 (lem:scalar-crossing), eq:scalar-signs. A height off the
sections lies between the consecutive sections at its cut in the ordered list. -/
theorem section_or_cut (x : Point m) (v : ℝ) (hord : StrictMono (fun i ↦ h i x)) :
    (∃ i, v = h i x) ∨ ∃ k : Fin (p + 1),
      (∀ i : Fin p, i.val < k.val → h i x < v) ∧
      (∀ i : Fin p, k.val ≤ i.val → v < h i x) := by
  classical
  by_cases he : ∃ i, v = h i x
  · exact Or.inl he
  right
  let above := Finset.univ.filter (fun i ↦ v < h i x)
  by_cases ha : above.Nonempty
  · let first := above.min' ha
    have hfirst : v < h first x := (Finset.mem_filter.mp (above.min'_mem ha)).2
    refine ⟨first.castSucc, ?_, ?_⟩
    · intro i hi
      apply lt_of_le_of_ne _ (fun hi' ↦ he ⟨i,hi'.symm⟩)
      apply le_of_not_gt
      intro hb
      exact (show i < first from hi).not_ge
        (above.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩))
    · intro i hi
      exact hfirst.trans_le (hord.monotone (show first ≤ i from hi))
  · refine ⟨Fin.last p, ?_, ?_⟩
    · intro i _
      apply lt_of_le_of_ne _ (fun hi ↦ he ⟨i,hi.symm⟩)
      exact le_of_not_gt fun hi ↦ ha ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    · intro i hi
      exact (i.isLt.not_ge hi).elim

/-- Lemma 2.39 (lem:scalar-crossing), reading a coordinate sign recovers
all three order tests, including equality at section points. -/
theorem order_of_equal_sign {a b c d : ℝ} (hs : Real.sign (a - b) = Real.sign (c - d)) :
    (a < b ↔ c < d) ∧ (a = b ↔ c = d) ∧ (b < a ↔ d < c) := by
  have hneg (r : ℝ) : Real.sign r = -1 ↔ r < 0 := by
    by_cases hn : r < 0
    · simp [Real.sign_of_neg hn,hn]
    · by_cases hp : 0 < r
      · norm_num [Real.sign_of_pos hp,hn]
      · have he : r = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
        simp [he]
  have hpos (r : ℝ) : Real.sign r = 1 ↔ 0 < r := by
    by_cases hp : 0 < r
    · simp [Real.sign_of_pos hp,hp]
    · by_cases hn : r < 0
      · norm_num [Real.sign_of_neg hn,hp]
      · have he : r = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
        simp [he]
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_neg (a := a), ← sub_neg (a := c), ← hneg, ← hneg, hs]
  · rw [← sub_eq_zero (a := a), ← sub_eq_zero (a := c), ← Real.sign_eq_zero_iff,
      ← Real.sign_eq_zero_iff (r := c - d), hs]
  · rw [← sub_pos (a := a), ← sub_pos (a := c), ← hpos, ← hpos, hs]

/-- Lemma 2.39 (lem:scalar-crossing), eq:scalar-signs. Two points with the
same sign vector belong to the same section or open band. Compatibility
therefore gives the same membership in the set. -/
theorem stack_membership_of_signs (ha : StackCompatible U h A)
    (hord : ∀ x ∈ U, StrictMono (fun i ↦ h i x))
    {x y : Point m} (hx : x ∈ U) (hy : y ∈ U) {v w : ℝ}
    (heq : signs (fun i ↦ v - h i x) = signs (fun i ↦ w - h i y)) :
    concatenate x (singletonCoord v) ∈ A ↔ concatenate y (singletonCoord w) ∈ A := by
  have ht (i : Fin p) := order_of_equal_sign
    (show Real.sign (v - h i x) = Real.sign (w - h i y) from
      congrArg Subtype.val (congrFun heq i))
  have hcell (C : Set (Point (m + 1))) (hc : C ⊆ A ∨ Disjoint C A)
      (hxC : concatenate x (singletonCoord v) ∈ C)
      (hyC : concatenate y (singletonCoord w) ∈ C) :
      concatenate x (singletonCoord v) ∈ A ↔ concatenate y (singletonCoord w) ∈ A := by
    rcases hc with hsub | hdis
    · exact iff_of_true (hsub hxC) (hsub hyC)
    · exact iff_of_false (Set.disjoint_left.mp hdis hxC) (Set.disjoint_left.mp hdis hyC)
  rcases section_or_cut x v (hord x hx) with ⟨i,hi⟩ | ⟨k,hl,hr⟩
  · have hj := (ht i).2.1.mp hi
    apply hcell (stackSection U h i) (ha.1 i)
    · exact ⟨x,hx,by rw [hi]⟩
    · exact ⟨y,hy,by rw [hj]⟩
  · have hv : InBand h k x v := ⟨fun i hi ↦ hl i (by omega),fun i hi ↦ hr i hi.ge⟩
    have hw : InBand h k y w :=
      ⟨fun i hi ↦ (ht i).2.2.mp (hv.1 i hi),fun i hi ↦ (ht i).1.mp (hv.2 i hi)⟩
    exact hcell (stackBand U h k) (ha.2 k) ⟨x,hx,v,hv,rfl⟩ ⟨y,hy,w,hw,rfl⟩

/-- Lemma 2.39 (lem:scalar-crossing), eq:scalar-signs. On the late open
base of a compatible ordered cylindrical decomposition, take as P
the sign vectors realized at those points of the stack lying in A. -/
theorem sign_graphs_of_stack {S : OMinimal} {J : Set ℝ} {𝓓 : Set (Set ℝ)}
    {b : ℝ → Point m} {p : ℕ+} {h : Fin p → Point m → ℝ}
    (ho : IsOpen U) (hd : S.DefSet U) (hlate : J ∩ b ⁻¹' U ∈ 𝓓)
    (hh : ∀ i, S.DefScalar U (h i)) (hc : ∀ i, ContDiffOn ℝ 1 (h i) U)
    (hord : ∀ x ∈ U, StrictMono (fun i ↦ h i x)) (ha : StackCompatible U h A) :
    Nonempty (SignGraphs S J 𝓓 A b) := by
  let P : Set (Fin p → SignValue) := {s | ∃ y ∈ U, ∃ w : ℝ,
    concatenate y (singletonCoord w) ∈ A ∧ s = signs (fun i ↦ w - h i y)}
  refine ⟨⟨U,ho,hd,hlate,p,P,h,hh,hc,?_⟩⟩
  intro x hx v
  constructor
  · exact fun hA ↦ ⟨x,hx,v,hA,rfl⟩
  · rintro ⟨y,hy,w,hA,heq⟩
    exact (stack_membership_of_signs ha hord hx hy heq).mpr hA

#print axioms section_or_cut
#print axioms order_of_equal_sign
#print axioms stack_membership_of_signs
#print axioms sign_graphs_of_stack
end DefinableGradient.ScalarCounts
