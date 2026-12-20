module

public import DefinableGradient.WorkPrimitiveVariation
public import DefinableGradient.DiskMetricGraph
public import DefinableGradient.QuadraticSecondSelection
public import DefinableGradient.RowsOriginal

/-! # Definability of the weight in the differential row estimate -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkPrimitive
open Matrix OMinimal Formula Minimum NormalChart

variable {S : OMinimal} {m : ℕ} {V : Set (Point m)} {M : ℝ}
  {f D : Point m × ℝ → ℝ}

open Choice

/-- Lemma 3.29 (lem:work-primitive, eq:kernel-payment), test the graph
of the scalar vertical derivative itself in arbitrary polynomial inputs. -/
theorem derivative_test (ho : IsOpen V) (hf : Density S V M f)
    {k : ℕ} (hk : 0 < k) {y : Point k → Point m} {t r : Point k → ℝ}
    (hy : Tuple y) (ht : Term t) (hr : Term r) :
    Test S (fun x ↦ (y x,t x) ∈ V ×ˢ Ioo 0 1 ∧
      r x = deriv (fun u ↦ f (y x,u)) (t x)) := by
  let Q := readPair ⁻¹' (V ×ˢ Ioo 0 1)
  let e := concatenate (0 : Point m) (singletonCoord 1)
  let g := f ∘ readPair (m := m)
  obtain ⟨hd,hc,hp⟩ := packed_density hf
  have hQ : IsOpen Q := (ho.prod isOpen_Ioo).preimage hp.continuous
  have he := Unary.direction_def hQ hd hc e
  apply iff_test (scalar he hk (Nat.succ_pos _) (hy.cat ht.single) hr)
  intro x
  have hq : concatenate (y x) (singletonCoord (t x)) ∈ Q ↔
      (y x,t x) ∈ V ×ˢ Ioo 0 1 := by
    change readPair (Cap.pair (y x,t x)) ∈ V ×ˢ Ioo 0 1 ↔ _
    rw [read_pair]
  rw [← hq]
  apply and_congr_right
  intro ha
  have hdiff : DifferentiableAt ℝ g (concatenate (y x) (singletonCoord (t x))) :=
    (hc.contDiffAt (hQ.mem_nhds ha)).differentiableAt one_ne_zero
  have hh (u) : g (concatenate (y x) (singletonCoord u)) = f (y x,u) :=
    congrArg f (read_pair (y x,u))
  have ht' := Unary.vertical_direction hdiff
  simp only [hh] at ht'
  exact iff_of_eq (congrArg (r x = ·) ht')

/-- Lemma 3.29 (lem:work-primitive, eq:kernel-payment). Use the two
signs of the derivative to give the graph of 1 + |∂ᵥ f| in Lemma 3.10. -/
theorem weight_def (hm : 0 < m) (ho : IsOpen V) (hf : Density S V M f) :
    DefPairMap S (V ×ˢ {z : Point 1 | z 0 ∈ Ioo (0 : ℝ) 1})
      (fun p ↦ singletonCoord (1 + |deriv (fun u ↦ f (p.1,u)) (p.2 0)|)) := by
  apply DiskMetric.product_graph hm
  intro k y z v hk hy hz hv
  have h : Test S (fun x ↦ ∃ r : ℝ, ((y x,z x 0) ∈ V ×ˢ Ioo 0 1 ∧
      r = deriv (fun u ↦ f (y x,u)) (z x 0)) ∧
      ((0 ≤ r ∧ v x 0 = 1 + r) ∨ (r ≤ 0 ∧ v x 0 = 1 - r))) := by
    apply exists_real hk
    let hr := second k 1 0
    exact (derivative_test ho hf (Nat.succ_pos _) (hy.lift 1) ((hz 0).lift 1) hr).conj
      ((((Formula.const 0).le hr S).conj
        (((hv 0).lift 1).eq ((Formula.const 1).add hr) S)).disj
        ((hr.le (Formula.const 0) S).conj (((hv 0).lift 1).eq ((Formula.const 1).sub hr) S)))
  apply iff_test h
  intro x
  constructor
  · rintro ⟨r,⟨ha,he⟩,hs⟩
    refine ⟨ha,?_⟩
    ext i
    rw [Subsingleton.elim i 0]
    change v x 0 = 1 + |deriv _ _|
    rw [← he]
    rcases hs with h | h
    · rw [abs_of_nonneg h.1,← h.2]
    · rw [abs_of_nonpos h.1,← sub_eq_add_neg,h.2]
  · rintro ⟨ha,hv'⟩
    refine ⟨_,⟨ha,rfl⟩,?_⟩
    rw [hv']
    change (0 ≤ _ ∧ 1 + |deriv _ _| = _) ∨ (_ ≤ 0 ∧ 1 + |deriv _ _| = _)
    rcases le_total 0 (deriv (fun u ↦ f (y x,u)) (z x 0)) with hp | hn
    · exact Or.inl ⟨hp,by rw [abs_of_nonneg hp]⟩
    · exact Or.inr ⟨hn,by rw [abs_of_nonpos hn,sub_eq_add_neg]⟩

#print axioms derivative_test
#print axioms weight_def

end DefinableGradient.Levels.WorkPrimitive
