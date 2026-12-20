module

public import DefinableGradient.WorkPrimitiveUniform
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.Compactness.Lindelof

/-! # Uniform finiteness for definable families of isolated points -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Polar.Exclusion
open Matrix OMinimal Formula Minimum NormalChart Time Levels Cover

variable {m k : ℕ} {S : OMinimal} {B : Point m → Set (Point k)}

/-- Proposition 6.8 (prop:return, eq:return-radial-count and
eq:return-level-count). The isolated points are discrete and thus
countable. Every positive-dimensional coordinate projection has
empty interior, so the o-minimal dimension theorem gives finiteness. -/
theorem isolated_finite {A : Set (Point k)} (hd : S.DefSet A)
    (hi : ∀ z ∈ A, ∀ᶠ u in 𝓝 z, u ∈ A → u = z) : A.Finite := by
  have hdis : IsDiscrete A := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro z hz
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hi z hz)
    refine ⟨_,Metric.isOpen_ball,Subset.antisymm ?_
      (singleton_subset_iff.mpr ⟨Metric.mem_ball_self hr,hz⟩)⟩
    exact fun _ h ↦ hs h.1 h.2
  have hc := (IsLindelof.of_coe (s := A)).countable_of_isDiscrete hdis
  apply dimension_zero_finite hd
  apply sSup_le
  rintro _ ⟨n,i,rfl,hn⟩
  rcases Nat.eq_zero_or_pos n with rfl | hp
  · simp
  let : NeZero n := ⟨hp.ne'⟩
  let p : Point k → Point n := fun x ↦ WithLp.toLp 2 (fun j ↦ x (i j))
  have hh : 0 < volume (interior (p '' A)) := isOpen_interior.measure_pos volume hn
  exact False.elim (hh.not_ge ((measure_mono interior_subset).trans_eq
    ((hc.image p).measure_zero volume)))

/-- Proposition 6.8 (prop:return, eq:return-radial-count and
eq:return-level-count). Apply uniform finiteness to all scalar
coordinate projections of the finite fibers. Their product bounds
the cardinality of the original fiber. -/
theorem finite_point_uniform (hk : 0 < k)
    (hd : Test S (fun z : Point (m + k) ↦ last m k z ∈ B (fstCoord m k z)))
    (hf : ∀ x, (B x).Finite) :
    ∃ n : ℕ+, ∀ x, (B x).encard ≤ n.val := by
  let A := fun (i : Fin k) (x : Point m) ↦ (fun z : Point k ↦ z i) '' B x
  have ha (i : Fin k) : ScalarFamily S (A i) := by
    have h : Test S (fun z : Point (m + 1) ↦ ∃ v ∈ B (fstCoord m 1 z), v i = z (Fin.last m)) := by
      apply exists_point (Nat.succ_pos _) hk
      have ht := second (m + 1) k
      have h' := (((first m 1).lift k).cat ht).mem (Nat.add_pos_right _ hk)
        (Nat.add_pos_right _ hk)
        (show S.DefSet {x : Point (m + k) | last m k x ∈ B (fstCoord m k x)} from hd)
      apply Test.conj _ ((ht i).eq ((coord (Fin.last m)).lift k) S)
      apply iff_test h'
      intro z
      simp only [mem_ofPred_eq,fstCoord_concat,last_concat]
    exact h
  choose N hN using fun i ↦ WorkPrimitive.finite_uniform S m (A i) (ha i)
    (fun x ↦ (hf x).image _)
  refine ⟨⟨(∏ i, N i) + 1,Nat.succ_pos _⟩,?_⟩
  intro x
  let H := Set.pi univ (fun i ↦ A i x)
  have h : B x ⊆ (fun z ↦ (WithLp.toLp 2 z : Point k)) '' H :=
    fun z hz ↦ ⟨z.ofLp,fun i _ ↦ ⟨z,hz,rfl⟩,rfl⟩
  refine (encard_mono h).trans ((encard_image_le _ _).trans ?_)
  dsimp only [H]
  rw [encard_pi_eq_prod_encard]
  refine le_trans (b := ∏ i, (N i : ℕ∞)) (Finset.prod_le_prod ?_) ?_
  · intro i _
    have he : (A i x).Finite := (hf x).image _
    rw [← he.cast_ncard_eq]
    exact_mod_cast hN i x
  · simp only [← Nat.cast_prod]
    exact_mod_cast Nat.le_succ _

#print axioms isolated_finite
#print axioms finite_point_uniform

end DefinableGradient.Polar.Exclusion
