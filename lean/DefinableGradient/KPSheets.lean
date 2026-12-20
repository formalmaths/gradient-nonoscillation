module

public import DefinableGradient.CoverUniform
public import DefinableGradient.CoverExceptional
public import DefinableGradient.CoverRank

/-! # Coordinate sheets for the instance of KP Proposition 1.4 -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.KP
open Cover Generic OMinimal Formula Minimum

variable {n m : ℕ} {S : OMinimal} {E : Set (Point n)}

/-- Lemma 2.37 (pre:cover). In a thin coordinate projection, discard
the closure of the exceptional base and enumerate the finite fibers
above a dense open subset. -/
theorem thin_sheets (hm : 0 < m) {A : Set (Point (m + 1))}
    (hd : S.DefSet A) (hi : interior A = ∅) :
    ∃ V, Good S univ V ∧ ∃ T : Set (Point m → ℝ), T.Finite ∧
      (∀ f ∈ T, S.DefScalar univ f ∧ ContDiffOn ℝ 1 f V) ∧
      ∀ x ∈ V, ∀ t : ℝ, concatenate x (singletonCoord t) ∈ A → ∃ f ∈ T, f x = t := by
  obtain ⟨B,hB,he,hfin⟩ := vertical_exceptional hd hi
  have hg : Good S univ (closure B)ᶜ := by
    have ht : interior (closure B) = ∅ := by
      simpa only [frontier,he,sdiff_empty] using Boundary.empty_frontier_interior S m B hB
    exact ⟨subset_univ _, isClosed_closure.isOpen_compl, S.complement (closure_def hB),
      fun x _ ↦ interior_eq_empty_iff_dense_compl.mp ht x⟩
  let D := fun x ↦ {t : ℝ | x ∉ B ∧ concatenate x (singletonCoord t) ∈ A}
  have hD : ScalarFamily S D :=
    ((first m 1).mem (Nat.succ_pos _) hm (S.complement hB)).conj
      (((first m 1).cat (coord (Fin.last m)).single).mem (Nat.succ_pos _) (Nat.succ_pos _) hd)
  have hf (x) : (D x).Finite := by
    by_cases hx : x ∈ B
    · exact finite_empty.subset fun _ h ↦ (h.1 hx).elim
    · exact (hfin x hx).subset fun _ h ↦ h.2
  obtain ⟨V,N,f,hv,hdef,hsm,hcover⟩ := smooth_sheets hm hD hf 1
  refine ⟨_,hv.inter hg,range f,finite_range _,?_,?_⟩
  · rintro _ ⟨j,rfl⟩
    exact ⟨hdef j,by simpa using (hsm j).mono (inter_subset_left (t := (closure B)ᶜ))⟩
  · intro x hx t ht
    obtain ⟨j,hj⟩ := hcover x hx.1 t ⟨fun h ↦ hx.2 (subset_closure h),ht⟩
    exact ⟨_,mem_range_self j,hj⟩

/-- Lemma 2.37 (pre:cover). Append one unused axis to the projection.
The dimension bound ensures empty interior in the extended projection.
For a base axis use the coordinate function itself. -/
theorem axis_sheets (hm : 0 < m) (hd : S.DefSet E) (he : dimension E ≤ (m : EReal))
    (i : Fin m ↪ Fin n) (a : Fin n) :
    ∃ V, Good S univ V ∧ ∃ T : Set (Point m → ℝ), T.Finite ∧
      (∀ f ∈ T, S.DefScalar univ f ∧ ContDiffOn ℝ 1 f V) ∧
      ∀ z ∈ E, select i z ∈ V → ∃ f ∈ T, f (select i z) = z a := by
  by_cases ha : a ∈ range i
  · obtain ⟨b,rfl⟩ := ha
    let f : Point m → ℝ := fun x ↦ x b
    refine ⟨univ,⟨Subset.rfl,isOpen_univ,Test.true_test S m,subset_closure⟩,
      {f},finite_singleton _,?_,fun z _ _ ↦ ⟨f,mem_singleton _,rfl⟩⟩
    rintro _ (rfl : _ = f)
    refine ⟨scalar_of_test ?_,(EuclideanSpace.proj b : Point m →L[ℝ] ℝ).contDiff.contDiffOn⟩
    exact (Test.true_test _ _).conj ((second m 1 0).eq (first m 1 b) S)
  let j : Fin (m + 1) ↪ Fin n := ⟨_, Fin.snoc_injective_of_injective i.injective ha⟩
  have hA : S.DefSet (select j '' E) := Boundary.coord_def S hd j
  have hthin : interior (select j '' E) = ∅ := by
    by_contra! h
    have hl : ((m + 1 : ℕ) : EReal) ≤ dimension E :=
      le_sSup ⟨m + 1,j,rfl,h⟩
    have : m + 1 ≤ m := by exact_mod_cast hl.trans he
    exact Nat.not_succ_le_self _ this
  obtain ⟨V,hv,T,hT,hg,hcov⟩ := thin_sheets hm hA hthin
  refine ⟨V,hv,T,hT,hg,?_⟩
  intro z hz hx
  apply hcov _ hx
  refine ⟨z,hz,?_⟩
  ext k
  change z (Fin.snoc (α := fun _ : Fin (m + 1) ↦ Fin n) i a k) =
    Fin.append (select i z).ofLp (singletonCoord (z a)).ofLp k
  induction k using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    exact (Fin.append_right (select i z).ofLp (singletonCoord (z a)).ofLp 0).symm
  | cast k =>
    rw [Fin.snoc_castSucc]
    exact (Fin.append_left (select i z).ofLp (singletonCoord (z a)).ofLp k).symm

/-- Lemma 2.37 (pre:cover). The product of the finite coordinate families
provides simultaneous smooth sheets above one dense open definable set. -/
theorem sheets (hm : 0 < m) (hd : S.DefSet E) (he : dimension E ≤ (m : EReal))
    (i : Fin m ↪ Fin n) :
    ∃ (V : Set (Point m)) (T : Set (Fin n → Point m → ℝ)),
      IsOpen V ∧ Dense V ∧ S.DefSet V ∧ T.Finite ∧
      (∀ f ∈ T, ∀ a, S.DefScalar univ (f a) ∧ ContDiffOn ℝ 1 (f a) V) ∧
      ∀ z ∈ E, select i z ∈ V → ∃ f ∈ T, ∀ a, f a (select i z) = z a := by
  let P := fun (a : Fin n) V ↦ ∃ T : Set (Point m → ℝ), T.Finite ∧
    (∀ f ∈ T, S.DefScalar univ f ∧ ContDiffOn ℝ 1 f V) ∧
    ∀ z ∈ E, select i z ∈ V → ∃ f ∈ T, f (select i z) = z a
  have hmono : ∀ a V W, W ⊆ V → P a V → P a W := by
    rintro a V W hw ⟨T,hT,hf,hc⟩
    exact ⟨T,hT,fun f h ↦ ⟨(hf f h).1,(hf f h).2.mono hw⟩,
      fun z hz hx ↦ hc z hz (hw hx)⟩
  obtain ⟨V,hv,h⟩ := good_finite (P := P) isOpen_univ
    (show S.DefSet (univ : Set (Point m)) from Test.true_test S m)
    (axis_sheets hm hd he i) hmono
  unfold P at h
  choose T ht hf hc using h
  refine ⟨V,_,hv.op,fun x ↦ hv.dense (mem_univ x),hv.defSet,Set.Finite.pi' ht,?_,?_⟩
  · exact fun f h a ↦ hf a (f a) (h a)
  · intro z hz hx
    choose f h₁ h₂ using fun a ↦ hc a z hz hx
    exact ⟨f,h₁,h₂⟩

#print axioms thin_sheets
#print axioms axis_sheets
#print axioms sheets

end DefinableGradient.KP
