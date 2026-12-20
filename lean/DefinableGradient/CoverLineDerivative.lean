module

public import DefinableGradient.CoverFinite
public import DefinableGradient.GenericLine
public import DefinableGradient.AmbientMetric

/-! # Comparing a definable unary derivative with one -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Cover
open Formula Minimum OMinimal
variable {S : OMinimal}

/-- Lemma 2.37 (pre:cover), alternative argument on the line.
A dense open restriction of the interior of a definable subset of the line
leaves only finitely many points, provided the restriction is definable. -/
theorem line_exceptional {V W : Set (Point 1)} (hv : S.DefSet V)
    (hw : Generic.Good S (interior V) W) : (V \ W).Finite := by
  have he : interior (V \ W) = ∅ := by
    by_contra h
    obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.mp h
    have hx' : x ∈ interior V := interior_mono sdiff_subset hx
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.mp (hw.dense hx') _ isOpen_interior hx
    exact (interior_subset hy).2 hy'
  have hd := Boundary.small_of_interior _ he
  apply dimension_zero_finite (S.difference hv hw.defSet)
  apply sSup_le
  rintro _ ⟨k, i, rfl, hp⟩
  have hk : (k : EReal) < ((1 : ℕ) : EReal) := by
    refine lt_of_le_of_lt ?_ hd
    exact le_sSup ⟨k, i, rfl, hp⟩
  have h : k < 1 := by exact_mod_cast hk
  simp [show k = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)]

/-- Lemma 2.37 (pre:cover), the weak derivative threshold is definable
on its entire domain. -/
theorem line_threshold {W : Set (Point 1)} {d : Point 1 → ℝ} (hd : S.DefScalar W d) :
    S.DefSet {x ∈ W | |d x| ≤ 1} := by
  have h : Test S (fun x ↦ ∃ y : ℝ, (x ∈ W ∧ y = d x) ∧ y ∈ Icc (-1 : ℝ) 1) := by
    apply exists_real one_pos
    exact (scalar hd (by decide) one_pos (first 1 1) (second 1 1 0)).conj
      ((second 1 1 0).inSet S (convex_Icc _ _))
  apply iff_test (Q := fun x ↦ x ∈ W ∧ |d x| ≤ 1) h
  intro x
  exact ⟨fun ⟨_, ⟨hx, rfl⟩, hy⟩ ↦ ⟨hx, abs_le.mpr hy⟩,
    fun hx ↦ ⟨_, ⟨hx.1, rfl⟩, abs_le.mp hx.2⟩⟩

/-- Lemma 2.37 (pre:cover). A definable graph over an arbitrary subset
of the line has a derivative except at finitely many base points. The two
derivative tests give finite unions of intervals, with no boundedness
condition on the base or the graph. -/
theorem line_derivative {A : Set ℝ} {f : ℝ → ℝ}
    (hf : S.DefScalar (singletonCoord '' A) (fun x ↦ f (x 0))) :
    ∃ U ⊆ A, (A \ U).Finite ∧ ∃ d : ℝ → ℝ, (∀ x ∈ U, HasDerivAt f (d x) x) ∧
      FiniteConvexUnion {x ∈ U | |d x| ≤ 1} ∧
      FiniteConvexUnion (U \ {x ∈ U | |d x| ≤ 1}) := by
  let V := singletonCoord '' A
  have hv : S.DefSet V := S.domain hf
  have hi : S.DefScalar (interior V) (fun x ↦ f (x 0)) :=
    S.defMap_subset one_pos one_pos hf (S.interior_def hv) interior_subset
  obtain ⟨W, hw, d, hd, hD⟩ := Generic.generic_line one_pos isOpen_interior hi
    (singletonCoord 1)
  let U := singletonCoord ⁻¹' W
  have hinj : Function.Injective singletonCoord :=
    fun _ _ h ↦ congrArg (fun x : Point 1 ↦ x 0) h
  have hs : U ⊆ A := by
    intro x hx
    obtain ⟨t, ht, he⟩ := interior_subset (hw.sub hx)
    exact hinj he ▸ ht
  have hfin : (A \ U).Finite := by
    apply ((line_exceptional hv hw).preimage hinj.injOn).subset
    exact fun _ hx ↦ ⟨mem_image_of_mem _ hx.1, hx.2⟩
  have ht := line_threshold hd
  refine ⟨U, hs, hfin, d ∘ singletonCoord, ?_, S.line ((S.defSet_pos one_pos _).mp ht),
    S.line ((S.defSet_pos one_pos _).mp (S.difference hw.defSet ht))⟩
  intro x hx
  have he : HasDerivAt (fun t ↦ f (x + t)) (d (singletonCoord x)) (x - x) := by
    simpa only [singletonCoord, ofLp_toLp, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, mul_one, sub_self] using hD (singletonCoord x) hx
  simpa only [Function.comp_def, add_sub_cancel, mul_one] using
    he.comp (h := fun z ↦ z - x) x ((hasDerivAt_id' x).sub_const x)

#print axioms line_exceptional
#print axioms line_threshold
#print axioms line_derivative
end DefinableGradient.Cover
