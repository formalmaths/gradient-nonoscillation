module

public import DefinableGradient.VerticalLiftCuts

/-! # The limiting list of ordered cut values -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.Vertical
open Matrix OMinimal Formula Minimum NormalChart Time ScalarCounts

variable (C : Width) {p e : Point C.k} {H : ℝ} {E : Set (Point (C.m + 1))}
  {Y : Point C.m → ℝ → Point (C.m + 1)}

/-- Lemma 3.33 (lem:s3-lift, eq:s3-cuts), assemble the cut map,
use 3.5 for the bounded vector, and retain the closed order conditions. -/
theorem cut_limit {l : ℕ} {α : Fin (l + 1) → Point C.m → ℝ} {O}
    (ho : O ∈ C.family) (hd : ∀ i, C.S.DefScalar O (α i))
    (hs : ∀ y ∈ O, α 0 y = 0 ∧ α (Fin.last l) y = 1 ∧
      (∀ i, α i y ∈ Icc 0 1) ∧ StrictMono (fun i ↦ α i y)) :
    ∃ v : Point (l + 1), v 0 = 0 ∧ v (Fin.last l) = 1 ∧ Monotone v.ofLp ∧
      ∀ δ : ℝ, 0 < δ → ∃ D ∈ C.family, D ⊆ O ∧
        ∀ y ∈ D, ∀ i, |α i y - v i| < δ := by
  let F := fun y ↦ WithLp.toLp 2 (fun i ↦ α i y)
  have hF : C.S.DefMap O F := by
    apply map_of_test
    have hn := Nat.add_pos_right C.m (Nat.succ_pos l)
    have hh : Test C.S (fun x : Point (C.m + (l + 1)) ↦ ∀ i, fstCoord C.m (l + 1) x ∈ O ∧
        last C.m (l + 1) x i = α i (fstCoord C.m (l + 1) x)) := by
      apply Test.all
      exact fun i ↦ scalar (hd i) hn C.positiveDim (first _ _) (second _ _ i)
    apply iff_test hh
    intro x
    exact ⟨fun h ↦ ⟨(h 0).1,PiLp.ext (fun i ↦ (h i).2)⟩,
      fun h i ↦ ⟨h.1,congrArg (fun q : Point (l + 1) ↦ q i) h.2⟩⟩
  have hb : Bornology.IsBounded (F '' O) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (l + 1),?_⟩
    rintro _ ⟨y,hy,rfl⟩
    rw [Real.le_sqrt (norm_nonneg _) (by positivity),EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin (l + 1), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have h := (hs y hy).2.2.1 i
        change ‖α i y‖ ^ 2 ≤ 1
        rw [Real.norm_of_nonneg h.1]
        exact pow_le_one₀ h.1 h.2
      _ = _ := by simp
  obtain ⟨v,hv⟩ := C.complete_family.convergence (q := ⟨_,Nat.succ_pos l⟩) ho F hb hF
  change Point (l + 1) at v
  have hlim (δ : ℝ) (hδ : 0 < δ) :
      ∃ D ∈ C.family, D ⊆ O ∧ ∀ y ∈ D, dist (F y) v < δ := by
    obtain ⟨E,he,h⟩ := hv _ (half_pos hδ)
    refine ⟨_,C.complete_family.inter_mem ho he,inter_subset_left,?_⟩
    intro y hy
    have hh := h y hy.1 hy.2
    rw [mul_one] at hh
    rw [dist_eq_norm]
    exact lt_of_le_of_lt hh (half_lt_self hδ)
  have hv' : v ∈ closure (F '' O) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨D,hD,hsub,h⟩ := hlim ε hε
    obtain ⟨y,hy⟩ := C.complete_family.member_nonempty hD
    exact ⟨_,mem_image_of_mem F (hsub hy),by rw [dist_comm]; exact h y hy⟩
  have hc (i : Fin (l + 1)) : Continuous (fun x : Point (l + 1) ↦ x i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (l + 1) ↦ ℝ) i).continuous
  have keep {D} (h : IsClosed D) (hh : ∀ y ∈ O, F y ∈ D) : v ∈ D :=
    closure_minimal (image_subset_iff.mpr hh) h hv'
  refine ⟨v,?_,?_,?_,?_⟩
  · exact keep (isClosed_eq (hc 0) (continuous_const (y := (0 : ℝ)))) (fun _ h ↦ (hs _ h).1)
  · exact keep (isClosed_eq (hc (Fin.last l)) (continuous_const (y := (1 : ℝ))))
      (fun _ h ↦ (hs _ h).2.1)
  · intro i j hij
    exact keep (isClosed_le (hc i) (hc j)) (fun _ h ↦ (hs _ h).2.2.2.monotone hij)
  · intro δ hδ
    obtain ⟨D,hD,hsub,h⟩ := hlim δ hδ
    refine ⟨D,hD,hsub,fun y hy i ↦ ?_⟩
    have h' := h y hy
    rw [dist_eq_norm] at h'
    exact (PiLp.norm_apply_le (F y - v) i).trans_lt h'

#print axioms cut_limit

end DefinableGradient.Visits.Vertical
