module

public import DefinableGradient.KPCells

/-! # The nonparametric specialization of Kurdyka–Parusiński Proposition 1.4 -/

@[expose] public section
noncomputable section
open Set WithLp
open scoped NNReal
namespace DefinableGradient.KP

variable {m r : ℕ} {C : ℝ≥0} {E : Set (Point m)}

/-- Lemma 2.37 (pre:cover). Adjoining the origin cannot
produce interior in a positive-dimensional projection that had none.
The projection to the point is covered by the inequality 0 ≤ j. -/
theorem dimension_insert_zero {j : ℕ} (he : dimension E ≤ (j : EReal)) :
    dimension (insert 0 E) ≤ (j : EReal) := by
  apply sSup_le
  rintro _ ⟨k, i, rfl, hi⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let π := fun x : Point m ↦ (toLp 2 fun a : Fin k ↦ x (i a) : Point k)
  let V := interior (π '' insert 0 E)
  have hV : IsOpen V := isOpen_interior
  have hne : ¬ V ⊆ {π 0} := by
    intro h
    have hs := interior_maximal h hV
    rw [interior_singleton] at hs
    exact (hi.mono hs).ne_empty rfl
  obtain ⟨v, hv, hn⟩ := not_subset.mp hne
  have hsub : V \ {π 0} ⊆ π '' E := by
    rintro w ⟨hw, hw'⟩
    obtain ⟨x, hx, rfl⟩ := interior_subset hw
    rcases hx with rfl | hx
    · exact (hw' rfl).elim
    · exact mem_image_of_mem π hx
  refine le_trans (le_sSup ?_) he
  exact ⟨k, i, rfl, v, interior_maximal hsub (hV.sdiff isClosed_singleton) ⟨hv, hn⟩⟩

/-- Lemma 2.37 (pre:cover, eq:graph-pieces). A band contributes one
independent parameter. In an unbounded fiber it suffices to parametrize
an open subinterval inside the fiber. -/
theorem Band.patch {I : Point m → Set ℝ} (hi : Band C E I) (hp : Cover.Patch E r) :
    Cover.Patch {z : Point (m + 1) | ∃ x ∈ E, ∃ t ∈ I x,
      z = concatenate x (singletonCoord t)} (r + 1) := by
  obtain ⟨f, g, hf, hg, hfg, hsub⟩ :
      ∃ f g : Point m → ℝ, ContDiffOn ℝ 1 f E ∧ ContDiffOn ℝ 1 g E ∧
        (∀ x ∈ E, f x < g x) ∧ ∀ x ∈ E, Ioo (f x) (g x) ⊆ I x := by
    cases hi with
    | full =>
      exact ⟨fun _ ↦ 0, fun _ ↦ 1, contDiffOn_const, contDiffOn_const,
        fun _ _ ↦ zero_lt_one, fun _ _ ↦ subset_univ _⟩
    | @above f hf =>
      exact ⟨f, fun x ↦ f x + 1, hf.1, hf.1.add contDiffOn_const,
        fun _ _ ↦ lt_add_one _, fun _ _ _ h ↦ h.1⟩
    | @below g hg =>
      exact ⟨fun x ↦ g x - 1, g, hg.1.sub contDiffOn_const, hg.1,
        fun _ _ ↦ sub_one_lt _, fun _ _ _ h ↦ h.2⟩
    | @between f g hf hg hfg =>
      exact ⟨f, g, hf.1, hg.1, hfg, fun _ _ ↦ Subset.rfl⟩
  obtain ⟨V, u, ho, hn, hu, hm, hd⟩ := Cover.patch_band hp hf hg hfg
  refine ⟨V, u, ho, hn, hu, hm.mono_right ?_, hd⟩
  rintro z ⟨x, hx, t, ht, he⟩
  exact ⟨x, hx, t, hsub x hx ht, he⟩

/-- Lemma 2.37 (pre:cover). In the recursion defining
a standard L-regular cell only bands increase the dimension. The chain
rule gives a full rank parametrization with that many variables. -/
theorem Standard.patch (hs : Standard C E r) : Cover.Patch E r := by
  induction hs with
  | point =>
    exact ⟨univ, id, isOpen_univ, univ_nonempty, contDiffOn_id, mapsTo_id _,
      fun _ _ ↦ Function.injective_of_subsingleton _⟩
  | graph _ hf ih => exact Cover.patch_graph ih hf.1
  | band _ hi ih => exact hi.patch ih

/-- Lemma 2.37 (pre:cover). When p = 0 there is a unique
parameter, and its fiber identifies with the original set. -/
theorem fiber_zero (A : Set (Point m)) : fiber m 0 A 0 = A := by
  have he (x : Point m) : concatenate x (0 : Point 0) = x := by
    ext i
    exact Fin.append_left _ _ i
  ext x
  change concatenate x (0 : Point 0) ∈ A ↔ x ∈ A
  rw [he]

#check @dimension_insert_zero
#check @Band.patch
#check @Standard.patch
#check @fiber_zero
#print axioms dimension_insert_zero
#print axioms Band.patch
#print axioms Standard.patch
#print axioms fiber_zero

/-- Lemma 2.37 (pre:cover, eq:graph-pieces). Apply
Kurdyka–Parusiński Proposition 1.4 to the single set E ∪ {0}, with no
parameters. Keep exactly the nonempty strata belonging to this set.
Their rotations preserve dimension, bounding each band count by j.
The external Proposition 1.4 is an explicit input to this step. -/
theorem select_cells (h : Proposition14) (S : OMinimal) (n : ℕ+) (j : ℕ)
    (E : Set (Point n)) (hd : S.DefSet E) (he : dimension E ≤ (j : EReal))
    (hj : j < n.val) :
    ∃ (C : ℝ≥0) (P : Set ((Point n ≃ₗᵢ[ℝ] Point n) × Set (Point n))),
      P.Finite ∧ P.Nonempty ∧
      (∀ x, x ∈ insert 0 E ↔ ∃ q ∈ P, q.1 x ∈ q.2) ∧
      ∀ q ∈ P, S.DefSet q.2 ∧ q.2.Nonempty ∧ ∃ r ≤ j, Standard C q.2 r := by
  have hn : 0 < n.val := Nat.zero_lt_of_lt hj
  have hd' : S.DefSet (insert 0 E) := by
    rw [← singleton_union]
    exact (S.defSet_pos hn _).mpr (S.boolean hn
      ((S.defSet_pos hn _).mp (S.defSingleton 0)) ((S.defSet_pos hn _).mp hd)).2.1
  have hdim := dimension_insert_zero he
  obtain ⟨C, hC⟩ := h n.val
  obtain ⟨k, B, R, hB, _, hreg, _, hsplit⟩ :=
    hC S 0 1 (fun _ ↦ insert 0 E) (fun _ ↦ hd')
  obtain ⟨J, hJ⟩ := hsplit 0
  have hcov : insert 0 E = ⋃ i ∈ J, B i := by
    simpa only [fiber_zero] using hJ 0
  let P := (fun i ↦ (R i, R i '' B i)) '' {i ∈ J | (B i).Nonempty}
  have hp : ∀ x, x ∈ insert 0 E ↔ ∃ q ∈ P, q.1 x ∈ q.2 := by
    intro x
    rw [hcov]
    constructor
    · intro hx
      obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
      exact ⟨_, ⟨i, ⟨hi, x, hx⟩, rfl⟩, mem_image_of_mem (R i) hx⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, hy⟩
      exact mem_iUnion₂.mpr ⟨i, hi.1, (R i).injective.mem_set_image.mp hy⟩
  obtain ⟨p, hp', _⟩ := (hp 0).mp (mem_insert _ _)
  refine ⟨C, P, (toFinite _).image _, ⟨p, hp'⟩, hp, ?_⟩
  rintro _ ⟨i, ⟨hi, hne⟩, rfl⟩
  refine ⟨rotate_defSet (hB i) (R i), hne.image _, ?_⟩
  have hstd := hreg 0 i
  simp only [fiber_zero] at hstd
  obtain ⟨r, hr⟩ := hstd.resolve_left hne.ne_empty
  refine ⟨r, ?_, hr⟩
  have hs : B i ⊆ insert 0 E := hcov.symm ▸ subset_iUnion₂ (s := fun i _ ↦ B i) i hi
  obtain ⟨V, f, ho, hv, hf, hm, hinj⟩ := hr.patch
  have hrank := Cover.parametrized_dimension ho hv hf
    (hm.mono_right (image_mono hs)) hinj
  rw [Cover.dimension_rotate hd' (R i)] at hrank
  exact_mod_cast hrank.trans hdim

#check @select_cells
#print axioms select_cells

end DefinableGradient.KP
