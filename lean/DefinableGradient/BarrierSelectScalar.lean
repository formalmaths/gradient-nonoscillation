module

public import DefinableGradient.QuadraticBoundsBase

/-! # Continuous scalar choices on a full-dimensional open restriction -/

@[expose] public section
noncomputable section
open Set
namespace DefinableGradient.Barrier
open Formula OMinimal Minimum Cover Generic NormalChart

/-- Lemma 2.58 (nri:s2:barrier), the definable choice and cell restriction
used for the two positive cutoffs. The base may be zero-dimensional. -/
theorem select_smooth_scalar {S : OMinimal} {m : ℕ} {U : Set (Point m)}
    (ho : IsOpen U) (hd : S.DefSet U) {F : Point m → ℝ → Prop}
    (hf : Fibers S (fun b ↦ {v : Point 1 | F b (v 0)}))
    (hne : ∀ b ∈ U, ∃ c : ℝ, F b c) :
    ∃ W, Good S U W ∧ ∃ c, S.DefScalar W c ∧ ContDiffOn ℝ 1 c W ∧ ∀ x ∈ W, F x (c x) := by
  classical
  have hn (x) (hx : x ∈ U) : ({v : Point 1 | F x (v 0)}).Nonempty := by
    obtain ⟨t,ht⟩ := hne x hx
    exact ⟨singletonCoord t,ht⟩
  have hchoice : ∃ f : Point m → Point 1, S.DefMap U f ∧ ∀ x ∈ U, F x (f x 0) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · let f (x : Point 0) : Point 1 := if hx : x ∈ U then (hn x hx).choose else 0
      refine ⟨f,RankAux.point_def S U f,?_⟩
      intro x hx
      simpa only [f,dite_eq_left hx,mem_ofPred_eq] using (hn x hx).choose_spec
    · exact hf.choice hm one_pos hd hn
  obtain ⟨f,hf,hsel⟩ := hchoice
  obtain ⟨W,hW,hreg⟩ := Unary.regular_base_map one_pos ho hd hf
  have hdf : S.DefScalar W (fun x ↦ f x 0) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact RankAux.point_def S W _
    · exact RankAux.coord_def hm one_pos (S.defMap_subset hm one_pos hf hW.defSet hW.sub) 0
  exact ⟨W,hW,_,hdf,(contDiffOn_euclidean.mp hreg 0),fun x hx ↦ hsel x (hW.sub hx)⟩

/-- Lemma 2.58 (nri:s2:barrier), selection of the cutoff for every smaller
level parameter, with a separate radius allowed for each parameter. -/
theorem select_level_cutoff {S : OMinimal} {m : ℕ} {A : Set (Point m)} (ho : IsOpen A)
    (hd : S.DefSet A) {P : Point m → ℝ → ℝ → Prop}
    (hP : ∀ {n : ℕ}, 0 < n → ∀ {b : Point n → Point m} {a r : Point n → ℝ},
      Tuple b → Term a → Term r → Test S (fun z ↦ P (b z) (a z) (r z)))
    (hne : ∀ b ∈ A, ∃ c ∈ Ioc (0 : ℝ) 1, ∀ a ∈ Ioo 0 c, ∃ r, P b a r) :
    ∃ E, Good S A E ∧ ∃ κ, S.DefScalar E κ ∧ ContinuousOn κ E ∧
      ∀ b ∈ E, κ b ∈ Ioc (0 : ℝ) 1 ∧ ∀ a ∈ Ioo 0 (κ b), ∃ r, P b a r := by
  let F (b : Point m) (c : ℝ) := c ∈ Ioc (0 : ℝ) 1 ∧ ∀ a ∈ Ioo 0 c, ∃ r, P b a r
  have hF : Fibers S (fun b ↦ {v : Point 1 | F b (v 0)}) := by
    let c := second m 1 0
    let a := second (m + 1) 1 0
    apply (c.inSet S (convex_Ioc 0 1)).conj
    apply all_reals (Nat.succ_pos _) (P := fun z a ↦ a ∈ Ioo 0 (last m 1 z 0) →
      ∃ r, P (fstCoord m 1 z) a r)
    apply both (((Formula.const 0).lt a S).conj (a.lt (c.lift 1) S))
    exact exists_real (Nat.succ_pos _) (P := fun z r ↦
      P (fstCoord m 1 (fstCoord _ 1 z)) (last _ 1 z 0) r)
      (hP (Nat.succ_pos _) (((first m 1).lift 1).lift 1) (a.lift 1) (second _ 1 0))
  obtain ⟨E,hE,κ,hκ,hc,hs⟩ := select_smooth_scalar ho hd hF hne
  exact ⟨E,hE,κ,hκ,hc.continuousOn,hs⟩

#print axioms select_smooth_scalar
#print axioms select_level_cutoff
end DefinableGradient.Barrier
