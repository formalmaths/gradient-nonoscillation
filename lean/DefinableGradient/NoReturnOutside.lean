module

public import DefinableGradient.NoReturnEnergy
public import DefinableGradient.Frontier
import DefinableGradient.DimensionOriginal

/-! # The exterior branch and the exceptional locus -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Barrier.NoReturn
open NormalChart OMinimal Formula Minimum

variable (C : Normal)

/-- Lemma 2.59 (nri:s2:noreturn), the second use of the fundamental
theorem of calculus, then the inverse chart on visits to Z. -/
theorem outside_convex (I) (hi : I ⊆ C.𝓙 ∩ C.B ⁻¹' outside C)
    (_hc : IsCompact I) (hv : Convex ℝ I) : Convex ℝ {t ∈ I | C.n t = 0} := by
  rw [convex_iff_ordConnected,ordConnected_iff]
  intro s hs t ht _ u hu
  have hui := hv.ordConnected.out hs.1 ht.1 hu
  have hj := C.time.domain C.visits.1
  have hseg : Icc s u ⊆ C.J := C.flow.interval.2.2.out (hj (hi hs.1).1) (hj (hi hui).1)
  have hd (v) (h : v ∈ Ioo s u) : HasDerivAt C.x 0 v := by
    have h₀ := stationary C (hi hs.1) (hi ht.1) hs.2 ht.2
      (show v ∈ Ioo s t from ⟨h.1,h.2.trans_le hu.2⟩)
    rw [← h₀]
    exact (C.flow.flow v (hseg (Ioo_subset_Icc_self h))).differentiableAt.hasDerivAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1
    (C.flow.path.continuousOn.mono hseg) hd intervalIntegrable_const
  have hx : C.x u = C.x s := sub_eq_zero.mp (by rw [← he]; simp)
  have hn := (C.coords _ (hi hui).1).2
  rw [hx,← (C.coords _ (hi hs.1).1).2] at hn
  exact ⟨hui,(congrArg Prod.snd hn).trans hs.2⟩

/-- Lemma 2.59 (nri:s2:noreturn), the finite-union dimension estimate
for the exceptional set. Test each coordinate projection with nonempty
interior, using the dimension theorem's closure identity. -/
theorem dimension_bound {m : ℕ} {S : OMinimal} {E F G : Set (Point m)}
    (he : S.DefSet E) (hg : G ⊆ E ∪ F) : dimension G ≤ max (dimension E) (dimension F) := by
  apply sSup_le
  rintro _ ⟨k,i,rfl,h⟩
  let π := fun x : Point m ↦ (WithLp.toLp 2 fun j ↦ x (i j) : Point k)
  let V := interior (π '' G)
  by_cases hh : V ⊆ closure (π '' E)
  · have hd := Boundary.frontier_thin (Boundary.coord_def S he i)
    have hn : (closure (interior (π '' E))).Nonempty :=
      h.mono (Boundary.dense_interior isOpen_interior hh hd)
    exact le_max_of_le_left (le_sSup ⟨k,i,rfl,closure_nonempty_iff.mp hn⟩)
  obtain ⟨x,hx,hne⟩ := not_subset.mp hh
  have hs : V \ closure (π '' E) ⊆ π '' F := by
    rintro z ⟨hz,hn⟩
    obtain ⟨y,hy,rfl⟩ := (show z ∈ π '' G from interior_subset hz)
    exact ⟨y,(hg hy).resolve_left (fun h ↦ hn (subset_closure ⟨y,h,rfl⟩)),rfl⟩
  have hn : (interior (π '' F)).Nonempty :=
    ⟨x,interior_maximal hs (isOpen_interior.sdiff isClosed_closure) ⟨hx,hne⟩⟩
  exact le_max_of_le_right (le_sSup ⟨k,i,rfl,hn⟩)

/-- Lemma 2.59 (nri:s2:noreturn), the open definable union and the exact
dimension estimate for its complement in U. -/
theorem outside_data {A} (ha : A ⊆ base C) (ho : IsOpen A) (hd : C.S.DefSet A)
    (hsmall : dimension (base C \ A) < (C.m : EReal)) :
    outside C ∪ A ⊆ C.U ∧ IsOpen (outside C ∪ A) ∧ C.S.DefSet (outside C ∪ A) ∧
    dimension (C.U \ (outside C ∪ A)) ≤ max (dimension (frontier (base C)))
      (dimension (base C \ A)) ∧
    max (dimension (frontier (base C))) (dimension (base C \ A)) < (C.m : EReal) := by
  have hb := (domain C).2.1
  have hz : C.S.DefSet (outside C) := C.S.interior_def (C.S.difference C.base.2 hb)
  refine ⟨union_subset (interior_subset.trans sdiff_subset)
    (ha.trans inter_subset_left),isOpen_interior.union ho,
    Test.disj (S := C.S) (P := fun b ↦ b ∈ outside C) (Q := fun b ↦ b ∈ A) hz hd,
    dimension_bound (OMinimal.frontier_def hb) ?_,
    max_lt (Boundary.dimension_original C.S _ _ hb).1 hsmall⟩
  rintro b ⟨hu,hn⟩
  by_cases h : b ∈ base C
  · exact Or.inr ⟨h,fun he ↦ hn (Or.inr he)⟩
  left
  refine ⟨?_,fun hi ↦ h (interior_subset hi)⟩
  by_contra he
  apply hn
  left
  exact interior_maximal (show C.U \ closure (base C) ⊆ C.U \ base C from
    fun _ h ↦ ⟨h.1,fun hz ↦ h.2 (subset_closure hz)⟩) (C.base.1.sdiff isClosed_closure) ⟨hu,he⟩

#print axioms outside_convex
#print axioms dimension_bound
#print axioms outside_data

end DefinableGradient.Barrier.NoReturn
