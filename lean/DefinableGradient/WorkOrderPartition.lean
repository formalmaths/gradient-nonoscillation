module

public import DefinableGradient.WorkOrderRecovered

/-! # The active-time partition of a profile trajectory -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.WorkOrder
open Matrix OMinimal Formula Minimum NormalChart

variable (C : Reserve) {V W : Set (Point C.m)} {r : ℕ} {M : ℝ}
    {e f v : Fin r → Point C.m × ℝ → ℝ} {d : Fin r → ℝ → ℝ}
variable {s t x : ℝ} {γ : ℝ → Point C.m × Point C.k}

variable {k : ℕ} {g : Fin k → Point C.m → ℝ} {τ : Fin k → Point C.m → Point C.k}
    {α β : Fin r → Point C.m → ℝ} {σ : Fin r → Point C.m × ℝ → Point C.k}
    {q : ℕ+} {l : Point C.m → Point q} {B R : ℝ}

/-- Theorem 3.32 (nri:tilted:order). Union of the sets Tν. -/
def exceptional (s t : ℝ) (γ : ℝ → Point C.m × Point C.k) (g : Fin k → Point C.m → ℝ) :=
  ⋃ j, {x ∈ Ioo s t | C.H (γ x) = g j (γ x).1}

/-- Theorem 3.32 (nri:tilted:order). Each graph equality is relatively closed. -/
theorem exceptional_measurable (hs : V ⊆ C.V)
    (hγ : ProfileTrajectory C.DK C.Y C.Z V s t γ) (hg : ∀ j, ContDiffOn ℝ 2 (g j) C.V) :
    MeasurableSet (exceptional C s t γ g) := by
  apply MeasurableSet.iUnion
  intro j
  obtain ⟨U,ho,he⟩ := continuousOn_iff_isClosed.mp
    (difference C C.mem.2 hs hγ (hg j)).1.continuousOn {0} isClosed_singleton
  have hh : {x ∈ Ioo s t | C.H (γ x) = g j (γ x).1} = Ioo s t ∩ U := by
    ext z
    by_cases hz : z ∈ Ioo s t
    · have he' := Set.ext_iff.mp he z
      simp only [mem_inter_iff,mem_preimage,mem_singleton_iff,sub_eq_zero,
        Ioo_subset_Icc_self hz, and_true] at he'
      simp only [mem_inter_iff,mem_ofPred_eq,hz,true_and]
      exact he'
    · simp only [mem_inter_iff,mem_ofPred_eq,hz,false_and]
  rw [hh]
  exact measurableSet_Ioo.inter ho.measurableSet

/-- Theorem 3.32 (nri:tilted:order, eq:work-pieces). Every interior
time belongs to exactly one open band or lies on a graph. -/
theorem path_partition (hv : V ∈ C.T) (hs : V ⊆ C.V)
    (hγ : ProfileTrajectory C.DK C.Y C.Z V s t γ)
    (hp : ∀ y ∈ C.V, Pieces {E | (y, E) ∈ C.E} (fun i ↦ α i y) (fun i ↦ β i y) (fun j ↦ g j y))
    (hb : ∀ y ∈ C.V, ∀ i, StrictMonoOn (fun t ↦ e i (y, t)) (Ioo 0 1) ∧
      BijOn (fun t ↦ e i (y, t)) (Ioo 0 1) (Ioo (α i y) (β i y))) :
    let ξ := fun i x ↦ label (α i) (β i) (e i) ((γ x).1, C.H (γ x))
    let T := exceptional C s t γ g
    (∀ x ∈ Ioo s t, (∃ i, ξ i x ∈ Ioo 0 1) ∨ x ∈ T) ∧
    (∀ x ∈ Ioo s t, ∀ i j, ξ i x ∈ Ioo 0 1 → ξ j x ∈ Ioo 0 1 → i = j) ∧
    (∀ x ∈ Ioo s t, ∀ i, ξ i x ∈ Ioo 0 1 → x ∉ T) := by
  intro ξ T
  have hy : ∀ x ∈ Ioo s t, (γ x).1 ∈ C.V :=
    fun _ hx ↦ hs (hγ.2.2.1 (Ioo_subset_Icc_self hx)).1
  have hi : ∀ x ∈ Ioo s t, ∀ i, ξ i x ∈ Ioo 0 1 ↔
      C.H (γ x) ∈ Ioo (α i (γ x).1) (β i (γ x).1) :=
    fun x hx i ↦ (label_active (hb _ (hy x hx) i).2 _).2.1
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have hz := visit_mono C C.mem.1 hs (path_visits C hv hγ (Ioo_subset_Icc_self hx))
    have h : C.H (γ x) ∈ {E | ((γ x).1, E) ∈ C.E} := (WorkSquare.actual C hz rfl).2.2.2.1
    rw [(hp _ (hy x hx)).2.2.2.2] at h
    rcases h with h|⟨j,hj⟩
    · obtain ⟨i,hi'⟩ := mem_iUnion.mp h
      exact .inl ⟨i,(hi x hx i).2 hi'⟩
    · exact .inr (mem_iUnion.mpr ⟨j,hx,hj.symm⟩)
  · intro x hx i j hu hv'
    have hu' := (hi x hx i).1 hu
    have hv'' := (hi x hx j).1 hv'
    have ord := (hp _ (hy x hx)).2.1
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((hu'.2.trans_le (ord i j h)).not_ge hv''.1.le)
    · exact h
    · exact False.elim ((hv''.2.trans_le (ord j i h)).not_ge hu'.1.le)
  · intro x hx i hu ht
    obtain ⟨j,_,hj⟩ := mem_iUnion.mp ht
    apply (hp _ (hy x hx)).2.2.2.1 j
    exact mem_iUnion.mpr ⟨i,by dsimp only; rw [← hj]; exact (hi x hx i).1 hu⟩

#print axioms exceptional
#print axioms exceptional_measurable
#print axioms path_partition

end DefinableGradient.Levels.WorkOrder
