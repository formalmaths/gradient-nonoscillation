module

public import DefinableGradient.PolarHeightProjection
public import DefinableGradient.VisitCostSigns

/-! # Signs of derivatives as definable functions of the physical state -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Height
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open FrameRows ExteriorOrder

variable (C : Excursions.Data) {t : ℝ} {y : Point C.m}

open FrameCalc FrameSmooth
variable {Ξ : Mat C.k} {S : Matrix (Fin C.k) (Fin C.m) ℝ}

variable {E : Set (Point (C.m + 1))} {τ : ℝ}

variable {φ : ℝ → Point (C.m + 1)}

variable {p : ℕ+} {l : Point (C.m + 1) → Point p}

/-- Theorem 4.8 (nri:polar, eq:polar-sign). Extend the derivative
of the physical observation in the direction X by zero off the open region. -/
theorem velocity (hE : E ∈ family C) (ho : IsOpen E)
    (hl : ContDiffOn ℝ 1 l E) (hd : C.S.DefMap E l) :
    ∃ f : Point (dim C.m C.k) → Point p, C.S.DefMap univ f ∧
      (∀ x ∉ region C E, f x = 0) ∧
      ∀ x ∈ region C E, f x = fderiv ℝ (l ∘ projection C) x (C.X x) := by
  classical
  let d := (dim C.m C.k).val
  let n := d + p.val
  let g := l ∘ projection C
  let V := region C E
  have hdim := (dim C.m C.k).pos
  have hn : 0 < n := Nat.add_pos_left hdim _
  obtain ⟨hV,hπ⟩ := projection_def C hE
  obtain ⟨hopen,hm,hc⟩ := region_data C hE ho
  have hj := RankAux.jacobian_def p.pos hopen
    (RankAux.compose_def (Nat.succ_pos _) hπ hd hm) (hl.comp hc hm)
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


/-- Theorem 4.8 (nri:polar, eq:polar-sign). The sign-valued function
ϑ is Cost.vector f. Its fibers are definable and its values on the path
are the signs of the derivatives of the observation coordinates. -/
theorem signs (hE : E ∈ family C) (ho : IsOpen E)
    (hl : ContDiffOn ℝ 1 l E) (hd : C.S.DefMap E l) :
    ∃ f : Point (dim C.m C.k) → Point p, C.S.DefMap univ f ∧
      (∀ t ∈ times C E, deriv (l ∘ C.Q) t = f (C.x t)) ∧
      ∀ t ∈ times C E, ∀ i, (Cost.vector (d := dim C.m C.k) (p := p) f (C.x t) i).val =
        Real.sign (deriv (fun b ↦ l (C.Q b) i) t) := by
  obtain ⟨f,hf,_,he⟩ := velocity C hE ho hl hd
  obtain ⟨hr,hp,hc⟩ := region_data C hE ho
  obtain ⟨ht,hj,hu,hx⟩ := observation C ho hl
  have hg := hl.comp hc hp
  have hd' (t) (h : t ∈ times C E) : deriv (l ∘ C.Q) t = f (C.x t) := by
    have hreg := (hg.contDiffAt (hr.mem_nhds (hx t h).1)).differentiableAt one_ne_zero
    have heq : l ∘ C.Q =ᶠ[𝓝 t] (l ∘ projection C) ∘ C.x := by
      filter_upwards [ht.mem_nhds h] with b hb using congrArg l (hx b hb).2.symm
    rw [heq.deriv_eq,he _ (hx t h).1]
    exact (hreg.hasFDerivAt.comp_hasDerivAt t (C.flow.flow t (hj h))).deriv
  refine ⟨f,hf,hd',?_⟩
  intro t h i
  have ha := ((hu.contDiffAt (ht.mem_nhds h)).differentiableAt one_ne_zero).hasDerivAt
  have hb : deriv (fun b ↦ l (C.Q b) i) t = deriv (l ∘ C.Q) t i :=
    ((EuclideanSpace.proj i : Point p →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t ha).deriv
  rw [hb,hd' t h]
  rfl

#print axioms velocity
#print axioms signs

end DefinableGradient.Polar.Height
