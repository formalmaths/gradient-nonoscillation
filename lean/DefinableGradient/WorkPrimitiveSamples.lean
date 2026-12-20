module

public import DefinableGradient.WorkPrimitiveMesh

/-! # Convergence of the finite list of midpoint samples -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkPrimitive
open Matrix OMinimal Formula Minimum NormalChart

variable {S : OMinimal} {m : ℕ+} {U V : Set (Point m)} {T : Set (Set (Point m))}
  {M : ℝ} {f D : Point m × ℝ → ℝ}

/-- Lemma 3.29 (lem:work-primitive, eq:kernel-mesh, eq:kernel-mass).
The scalar consequence of 3.5 for the finitely many evaluations and
later for the bounded definable endpoints. -/
theorem scalar_cauchy (hT : CompleteOpenFamily S U T) (hv : V ∈ T)
    {g : Point m → ℝ} {B : ℝ} (hb : ∀ y ∈ V, |g y| ≤ B) (hd : S.DefScalar V g)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ E ∈ T, E ⊆ V ∧ ∀ y ∈ E, ∀ z ∈ E, |g y - g z| ≤ δ := by
  have h : Bornology.IsBounded ((singletonCoord ∘ g) '' V) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨B,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    change ‖Barrier.scalarIsometry (g y)‖ ≤ B
    rw [Barrier.scalarIsometry.norm_map,Real.norm_eq_abs]
    exact hb y hy
  obtain ⟨p,hp⟩ := hT.convergence (q := 1) hv (singletonCoord ∘ g) h hd
  obtain ⟨E,hE,he⟩ := hp (δ/2) (half_pos hδ)
  refine ⟨E ∩ V,hT.inter_mem hE hv,inter_subset_right,?_⟩
  have hh (y) (hy : y ∈ E ∩ V) : |g y - p 0| ≤ δ/2 := by
    have hu := he y hy.2 hy.1
    rw [mul_one] at hu
    let q : Point 1 := p
    have hh' : ‖singletonCoord (g y) - q‖ ≤ δ/2 := hu
    exact (PiLp.norm_apply_le (singletonCoord (g y) - q) 0).trans hh'
  intro y hy z hz
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp (hh y hy),abs_le.mp (hh z hz)])

/-- Lemma 3.29 (lem:work-primitive, eq:kernel-mesh), take a common
member of the family for all midpoint samples of a fixed mesh. -/
theorem samples (hT : CompleteOpenFamily S U T) (hv : V ∈ T)
    (hf : Density S V M f) (n : ℕ+) {δ : ℝ} (hδ : 0 < δ) :
    ∃ E ∈ T, E ⊆ V ∧ ∀ y ∈ E, ∀ z ∈ E, ∀ i < n.val,
      |f (y,mid n i) - f (z,mid n i)| ≤ δ := by
  have step (i : ℕ) (hi : i < n.val) :
      ∃ E ∈ T, E ⊆ V ∧ ∀ y ∈ E, ∀ z ∈ E, |f (y,mid n i) - f (z,mid n i)| ≤ δ := by
    obtain ⟨ha,hb,hm,_⟩ := midpoint n hi
    have ht : mid n i ∈ Ioo 0 1 := ⟨ha.trans_lt hm.1,hm.2.trans_le hb⟩
    refine scalar_cauchy hT hv (g := fun x ↦ f (x,mid n i)) (B := M) ?_ ?_ hδ
    · intro x hx
      have h := hf.2.1 (show (x,mid n i) ∈ V ×ˢ Ioo 0 1 from ⟨hx,ht⟩)
      rw [abs_of_nonneg h.1.le]
      exact h.2
    · apply scalar_of_test
      apply iff_test (scalar (packed_density hf).1 (Nat.succ_pos _) (Nat.succ_pos _)
        ((first m.val 1).cat (Formula.const (mid n i)).single) (second m.val 1 0))
      intro x
      change (Choice.readPair (Cap.pair (fstCoord m.val 1 x,mid n i)) ∈ V ×ˢ Ioo 0 1 ∧
        _ = f (Choice.readPair (Cap.pair (fstCoord m.val 1 x,mid n i)))) ↔ _
      simp only [Choice.read_pair,mem_prod,ht,and_true]
  have aux (s : Finset ℕ) : ∃ E ∈ T, E ⊆ V ∧ ∀ y ∈ E, ∀ z ∈ E, ∀ i ∈ s, i < n.val →
      |f (y,mid n i) - f (z,mid n i)| ≤ δ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,hv,Subset.rfl,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨E,hE,hvE,he⟩ := ih
      by_cases hi : i < n.val
      · obtain ⟨F,hF,_,hh⟩ := step i hi
        refine ⟨_,hT.inter_mem hE hF,inter_subset_left.trans hvE,fun y hy z hz k hk hkn ↦ ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact hh y hy.2 z hz.2
        · exact he y hy.1 z hz.1 k hk hkn
      · refine ⟨_,hE,hvE,fun y hy z hz k hk hkn ↦ he y hy z hz k ?_ hkn⟩
        exact (Finset.mem_insert.mp hk).resolve_left (fun e ↦ hi (e ▸ hkn))
  obtain ⟨E,hE,hsub,he⟩ := aux (Finset.range n.val)
  exact ⟨_,hE,hsub,fun y hy z hz i hi ↦ he y hy z hz i (Finset.mem_range.mpr hi) hi⟩

#print axioms scalar_cauchy
#print axioms samples

end DefinableGradient.Levels.WorkPrimitive
