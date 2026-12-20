module

public import DefinableGradient.VerticalLiftLimit

/-! # The last cut with zero limit -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.Vertical
open Matrix OMinimal Formula Minimum NormalChart Time ScalarCounts

variable (C : Width) {p e : Point C.k} {H : ℝ} {E : Set (Point (C.m + 1))}
  {Y : Point C.m → ℝ → Point (C.m + 1)}

/-- Lemma 3.33 (lem:s3-lift, eq:s3-cuts). The largest index with
zero limit has a successor, with limit in (0,1]. -/
theorem last_zero {l : ℕ} (v : Point (l + 1)) (h0 : v 0 = 0)
    (h1 : v (Fin.last l) = 1) (hm : Monotone v.ofLp) :
    ∃ i : Fin l, v i.castSucc = 0 ∧ 0 < v i.succ ∧ v i.succ ≤ 1 := by
  classical
  let S := Finset.univ.filter (fun i ↦ v i = 0)
  have hs : S.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩⟩
  let j := S.max' hs
  have hj : v j = 0 := (Finset.mem_filter.mp (S.max'_mem hs)).2
  have hjl : j.val < l := by
    by_contra! h
    have he : j = Fin.last l := Fin.ext (le_antisymm (Nat.le_of_lt_succ j.isLt) h)
    rw [he,h1] at hj
    exact one_ne_zero hj
  let i : Fin l := ⟨j.val,hjl⟩
  have hi : j < i.succ := Nat.lt_succ_self _
  refine ⟨i,hj,?_,(hm (Fin.le_last i.succ)).trans_eq h1⟩
  have hp : 0 ≤ v i.succ := hj.symm.trans_le (hm hi.le)
  exact hp.lt_of_ne fun hn ↦ hi.not_ge
    (Finset.le_max' S _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn.symm⟩))

/-- Lemma 3.33 (lem:s3-lift), take θ = vᵢ₊₁/4 and the corresponding
truth value. The upper and lower cuts have the required family estimates. -/
theorem selected (hd : C.S.DefSet E) (hY : ∀ b ∈ C.U, ∀ s, Y b s = concatenate b
      (singletonCoord (⟪e, C.h b⟫ + C.a b * (⟪e, p⟫ + s)))) :
    ∃ O ∈ C.family, IsOpen O ∧ ∃ (α β : Point C.m → ℝ) (θ : ℝ) (flag : Bool),
      C.S.DefScalar O α ∧ ContinuousOn α O ∧ ContinuousOn β O ∧ θ ∈ Ioo 0 1 ∧
      (∀ y ∈ O, α y ∈ Icc 0 1 ∧ α y < β y ∧
        ∀ s ∈ Ioo (α y) (β y), (Y y s ∈ E ↔ flag = true)) ∧
      (∀ ν : ℝ, 0 < ν → ∃ V ∈ C.family, V ⊆ O ∧ ∀ y ∈ V, α y < ν/4) ∧
      ∃ V ∈ C.family, V ⊆ O ∧ ∀ y ∈ V, 2 * θ < β y := by
  obtain ⟨O,hO,ho,l,a,τ,ha,hh⟩ := cuts C hd hY
  obtain ⟨v,h0,h1,hm,hv⟩ := cut_limit C hO (fun i ↦ (ha i).1)
    (fun y hy ↦ ⟨(hh y hy).1,(hh y hy).2.1,(hh y hy).2.2.1,(hh y hy).2.2.2.1⟩)
  obtain ⟨i,hi,hp,hle⟩ := last_zero v h0 h1 hm
  refine ⟨O,hO,ho,a i.castSucc,a i.succ,v i.succ / 4,τ i,(ha _).1,
    (ha _).2.continuousOn,(ha _).2.continuousOn,⟨by positivity,by linarith⟩,?_,?_,?_⟩
  · intro y hy
    obtain ⟨_,_,hb,hs,ht⟩ := hh y hy
    exact ⟨hb _,hs (Fin.castSucc_lt_succ (i := i)),ht i⟩
  · intro ν hν
    obtain ⟨V,hV,hs,h⟩ := hv (ν/4) (by positivity)
    refine ⟨V,hV,hs,fun y hy ↦ ?_⟩
    have hu := (abs_lt.mp (h y hy i.castSucc)).2
    rwa [hi,sub_zero] at hu
  · obtain ⟨V,hV,hs,h⟩ := hv (v i.succ / 2) (by positivity)
    exact ⟨V,hV,hs,fun y hy ↦ by linarith [(abs_lt.mp (h y hy i.succ)).1]⟩

#print axioms last_zero
#print axioms selected

end DefinableGradient.Visits.Vertical
