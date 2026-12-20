module

public import DefinableGradient.FiberMonotone
public import DefinableGradient.UnaryCoords
public import DefinableGradient.ScalarSide

/-! # Definability of the fixed-base functions used in the derivative limits -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DefinableGradient.Unary
open OMinimal Formula Minimum

/-- Lemma 2.53 (nri:s2:diff). Restrict a definable function to the
vertical interval above a fixed base and extend its germ to the unit interval. -/
theorem slice_germ {S : OMinimal} {m : ℕ} {O : Set (Point (m + 1))}
    {d : Point (m + 1) → ℝ} (hd : S.DefScalar O d) (x : Point m)
    {b : ℝ} (hb : 0 < b) (hO : ∀ s ∈ Ioo 0 b, concatenate x (singletonCoord s) ∈ O) :
    ∃ F : ℝ → ℝ, S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun u ↦ F (u 0)) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), F s = d (concatenate x (singletonCoord s)) := by
  let f (s : ℝ) := d (concatenate x (singletonCoord s))
  have hI := Arc.real_range S (convex_Ioo (0 : ℝ) b)
  have ht : S.DefScalar (singletonCoord '' Ioo 0 b) (fun u ↦ f (u 0)) := by
    apply scalar_of_test
    have hx : Tuple (fun _ : Point 2 ↦ x) := fun i ↦ Formula.const (x i)
    have ha := (first 1 1).mem (by decide) one_pos hI
    have hv := scalar hd (by decide : 0 < 2) (Nat.succ_pos _)
      (hx.cat (first 1 1 0).single) (second 1 1 0)
    apply iff_test (ha.conj hv)
    intro z
    apply and_congr_right
    rintro ⟨t,ht,he⟩
    have he' := congrArg (fun y : Point 1 ↦ y 0) he
    change t = fstCoord 1 1 z 0 at he'
    exact and_iff_right (hO _ (he' ▸ ht))
  obtain ⟨F,hF,he⟩ := extend_coords S (k := 1) (fun t ↦ singletonCoord (f t)) ht
  refine ⟨F 0,hF 0,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hb zero_lt_one)] with s hs using he 0 s hs

/-- Lemma 2.53 (nri:s2:diff), encode s times the absolute derivative on
the fixed fiber by its positive and negative polynomial tests. -/
theorem weighted_germ {S : OMinimal} {F : ℝ → ℝ}
    (hF : S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ F (x 0))) :
    S.DefScalar (singletonCoord '' Icc (0 : ℝ) 1) (fun x ↦ x 0 * |F (x 0)|) := by
  apply scalar_of_test
  have ht : Test S (fun z : Point 2 ↦ ∃ a : ℝ,
      (fstCoord 1 1 z ∈ singletonCoord '' Icc (0 : ℝ) 1 ∧ a = F (fstCoord 1 1 z 0)) ∧
      ((0 ≤ a ∧ last 1 1 z 0 = fstCoord 1 1 z 0 * a) ∨
       (a ≤ 0 ∧ last 1 1 z 0 = fstCoord 1 1 z 0 * (0 - a)))) := by
    apply exists_real (by decide)
    let v := second 2 1 0
    let t := (first 1 1 0).lift 1
    let y := (second 1 1 0).lift 1
    exact (scalar hF (by decide) one_pos ((first 1 1).lift 1) v).conj
      ((((Formula.const 0).le v S).conj (y.eq (t.mul v) S)).disj
       ((v.le (Formula.const 0) S).conj (y.eq (t.mul ((Formula.const 0).sub v)) S)))
  apply iff_test ht
  intro z
  constructor
  · rintro ⟨a,⟨hz,rfl⟩,h⟩
    exact ⟨hz,h.elim (fun ⟨ha,hy⟩ ↦ by rwa [abs_of_nonneg ha])
      (fun ⟨ha,hy⟩ ↦ by simpa [abs_of_nonpos ha] using hy)⟩
  · rintro ⟨hz,hy⟩
    refine ⟨_,⟨hz,rfl⟩,?_⟩
    rcases le_total 0 (F (fstCoord 1 1 z 0)) with h | h
    · exact Or.inl ⟨h,by rwa [abs_of_nonneg h] at hy⟩
    · exact Or.inr ⟨h,by simpa [abs_of_nonpos h] using hy⟩

#print axioms slice_germ
#print axioms weighted_germ
end DefinableGradient.Unary
