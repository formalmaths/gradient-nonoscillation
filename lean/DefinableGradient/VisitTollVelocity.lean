module

public import DefinableGradient.VisitTollProjection

/-! # The definable observation velocity extended by zero -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Visits.Toll
open Matrix OMinimal Formula Minimum Time NormalChart

variable (C : DiskVisits) {p : ℕ+} {R τ : ℝ} {E : Set (Point C.m)}
  {l : Point C.m → Point p} {F : ℝ → ℝ}

/-- Proposition 3.40 (nri:glorder:toll, eq:s3-native-derivative).
Form the rectangular Jacobian and apply it to the physical field on V₀.
The second graph disjunct defines precisely zero on its complement. -/
theorem velocity (hE : E ∈ C.family) (ho : IsOpen E) (hs : E ⊆ C.W)
    (hl : ContDiffOn ℝ 1 l E) (hd : C.S.DefMap E l) :
    ∃ f : Point (dim C.m C.k) → Point p, C.S.DefMap univ f ∧
      (∀ x ∉ region C E, f x = 0) ∧
      ∀ x ∈ region C E, f x = fderiv ℝ (l ∘ proj C) x (C.X x) := by
  classical
  let d := (dim C.m C.k).val
  let n := d + p.val
  let g := l ∘ proj C
  let V := region C E
  have hdim := (dim C.m C.k).pos
  have hn : 0 < n := Nat.add_pos_left hdim _
  obtain ⟨hV,hπ⟩ := projection_def C hE hs
  obtain ⟨hopen,hm,hc⟩ := region_data C ho hs
  have hj := RankAux.jacobian_def p.pos hopen
    (RankAux.compose_def C.positiveDim hπ hd hm) (hl.comp (hc.of_le (by norm_num)) hm)
  have hX := metric_field_def (d := dim C.m C.k) C.flow.domain C.flow.openDomain
    C.flow.regular C.flow.definableF C.flow.metric C.flow.definableM C.flow.field
  let x := fstCoord d p.val
  let y := last d p.val
  have h : Test C.S (fun t ↦ ∃ a : Point (p.val * d), ∃ u : Point d,
      (x t ∈ V ∧ a = flatten (jacobian g (x t))) ∧ (x t ∈ C.Ω ∧ u = C.X (x t)) ∧
      y t = toEuclideanLin (unflat p.val d a) u) := by
    apply exists_point hn (Nat.mul_pos p.pos hdim)
    apply exists_point (Nat.add_pos_left hn _) hdim
    have hN := Nat.add_pos_right (n + p.val * d) hdim
    have hx := ((first d p.val).lift (p.val * d)).lift d
    have ha := (second n (p.val * d)).lift d
    exact (graph hj hN hdim hx ha).conj ((graph hX hN hdim hx (second _ d)).conj
      ((((second d p.val).lift (p.val * d)).lift d).eq
        (action_terms (a := p.val) (b := d) ha (second _ d)) C.S))
  let f := fun u ↦ if u ∈ V then fderiv ℝ g u (C.X u) else 0
  refine ⟨f,?_,fun _ hu ↦ ite_eq_right hu,fun _ hu ↦ ite_eq_left hu⟩
  have hz : Tuple (fun _ : Point n ↦ (0 : Point p)) := fun _ ↦ Formula.const 0
  apply map_of_test
  apply iff_test (h.disj (((first d p.val).mem hn hdim hV).neg.conj
    ((second d p.val).eq hz C.S)))
  intro t
  have he : toEuclideanLin (unflat p.val d (flatten (jacobian g (x t)))) (C.X (x t)) =
      fderiv ℝ g (x t) (C.X (x t)) := by
    rw [unflat_flatten,jacobian,LinearEquiv.apply_symm_apply]
    rfl
  constructor
  · rintro (⟨_,_,⟨hu,rfl⟩,⟨_,rfl⟩,hy⟩|⟨hu,hy⟩)
    · exact ⟨mem_univ _,(hy.trans he).trans (ite_eq_left hu).symm⟩
    · exact ⟨mem_univ _,hy.trans (ite_eq_right hu).symm⟩
  · rintro ⟨_,hy⟩
    change y t = f (x t) at hy
    by_cases ht : x t ∈ V
    · simp only [f,ht,ite_true] at hy
      exact Or.inl ⟨_,_,⟨ht,rfl⟩,⟨ht.1,rfl⟩,hy.trans he.symm⟩
    · simp only [f,ht,ite_false] at hy
      exact Or.inr ⟨ht,hy⟩

#print axioms velocity

end DefinableGradient.Visits.Toll
