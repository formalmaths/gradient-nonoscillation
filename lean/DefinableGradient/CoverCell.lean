module

public import DefinableGradient.CoverBand
public import DefinableGradient.CoverPatch
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Graph and band construction of standard L-regular cells -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Cover

/-- Lemma 2.37 (pre:cover), a bounded relative differential as in KP (1.1).
Only the existence of bounded representatives is required. -/
def RegularHeight {m : ℕ} (E : Set (Point m)) (f : Point m → ℝ) : Prop :=
  ContDiffOn ℝ 1 f E ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ E, ∃ D : Point m →L[ℝ] ℝ,
    HasFDerivWithinAt f D E x ∧ ‖D‖ ≤ K

/-- Lemma 2.37 (pre:cover), open fibers with finite or infinite ends. -/
inductive Strip {m : ℕ} (E : Set (Point m)) : (Point m → Set ℝ) → Prop where
  | full : Strip E (fun _ ↦ univ)
  | above {f} (hf : RegularHeight E f) : Strip E (fun x ↦ Ioi (f x))
  | below {g} (hg : RegularHeight E g) : Strip E (fun x ↦ Iio (g x))
  | between {f g} (hf : RegularHeight E f) (hg : RegularHeight E g)
      (hlt : ∀ x ∈ E, f x < g x) : Strip E (fun x ↦ Ioo (f x) (g x))

/-- Lemma 2.37 (pre:cover), the nonempty recursive cells used here.
The index r counts the band coordinates. There is no cover hypothesis in a cell. -/
inductive Cell : {m : ℕ} → Set (Point m) → ℕ → Prop where
  | point : Cell (univ : Set (Point 0)) 0
  | graph {m r} {E : Set (Point m)} {f : Point m → ℝ}
      (base : Cell E r) (h : RegularHeight E f) :
      Cell ((fun x ↦ concatenate x (singletonCoord (f x))) '' E) r
  | band {m r} {E : Set (Point m)} {I : Point m → Set ℝ}
      (base : Cell E r) (h : Strip E I) :
      Cell {z : Point (m + 1) | ∃ x ∈ E, ∃ t ∈ I x, z = concatenate x (singletonCoord t)} (r + 1)

variable {m r : ℕ} {E : Set (Point m)} {I : Point m → Set ℝ}

/-- Lemma 2.37 (pre:cover), the derivative estimate near each base point. -/
theorem RegularHeight.local_bound {f : Point m → ℝ} (h : RegularHeight E f) :
    ∃ K : ℝ, 0 ≤ K ∧ LocalBound E f K := by
  obtain ⟨K,hK,hd⟩ := h.2
  exact ⟨1 + K, add_nonneg zero_le_one hK, derivative_local hd⟩

/-- Lemma 2.37 (pre:cover), the scalar estimate for all four kinds of band. -/
theorem Strip.control (h : Strip E I) (hw : Whitney E) :
    Whitney {z : Point (m + 1) | ∃ x ∈ E, ∃ t ∈ I x, z = concatenate x (singletonCoord t)} := by
  cases h with
  | full => simpa only [mem_univ,true_and] using whitney_full hw
  | above hf =>
    obtain ⟨K,hK,hd⟩ := hf.local_bound
    exact whitney_above hw hK hd
  | below hg =>
    obtain ⟨K,hK,hd⟩ := hg.local_bound
    exact whitney_below hw hK hd
  | between hf hg hlt =>
    obtain ⟨K,hK,hf'⟩ := hf.local_bound
    obtain ⟨L,hL,hg'⟩ := hg.local_bound
    exact whitney_band hw hK hL hf' hg' hlt

/-- Lemma 2.37 (pre:cover), a patch of a subset is a patch of the larger set. -/
theorem Patch.mono {T : Set (Point m)} (he : Patch E r) (h : E ⊆ T) : Patch T r := by
  obtain ⟨V,f,ho,hv,hf,ht,hi⟩ := he
  exact ⟨V,f,ho,hv,hf,ht.mono_right h,hi⟩

/-- Lemma 2.37 (pre:cover). Infinite ends may be cut down to a finite
interval for the lower dimension bound only. -/
theorem Strip.patch (h : Strip E I) (hp : Patch E r) :
    Patch {z : Point (m + 1) | ∃ x ∈ E, ∃ t ∈ I x,
      z = concatenate x (singletonCoord t)} (r + 1) := by
  cases h with
  | full =>
    refine (patch_band (f := fun _ ↦ 0) (g := fun _ ↦ 1) hp
      contDiffOn_const contDiffOn_const (fun _ _ ↦ zero_lt_one)).mono ?_
    rintro _ ⟨x,hx,t,_,rfl⟩
    exact ⟨x,hx,t,mem_univ _,rfl⟩
  | @above f hf =>
    refine (patch_band (g := fun x ↦ f x + 1) hp hf.1
      (hf.1.add contDiffOn_const) (fun x _ ↦ lt_add_one _)).mono ?_
    rintro _ ⟨x,hx,t,ht,rfl⟩
    exact ⟨x,hx,t,ht.1,rfl⟩
  | @below g hg =>
    refine (patch_band (f := fun x ↦ g x - 1) hp (hg.1.sub contDiffOn_const)
      hg.1 (fun _ _ ↦ sub_one_lt _)).mono ?_
    rintro _ ⟨x,hx,t,ht,rfl⟩
    exact ⟨x,hx,t,ht.2,rfl⟩
  | between hf hg hlt => exact patch_band hp hf.1 hg.1 hlt

/-- Lemma 2.37 (pre:cover). Every nonempty cell has a patch parametrized
by the band coordinates, and the scalar Whitney estimate holds on the cell. -/
theorem Cell.patch_control (he : Cell E r) : Patch E r ∧ Whitney E := by
  induction he with
  | point =>
    exact ⟨⟨univ,id,isOpen_univ,univ_nonempty,contDiffOn_id,mapsTo_id _,
      fun _ _ ↦ Function.injective_of_subsingleton _⟩,whitney_convex convex_univ⟩
  | graph _ h ih =>
    obtain ⟨K,hK,hd⟩ := h.local_bound
    exact ⟨patch_graph ih.1 h.1,whitney_graph ih.2 hK hd⟩
  | band _ h ih => exact ⟨h.patch ih.1,h.control ih.2⟩

#print axioms RegularHeight
#print axioms Strip
#print axioms Cell
#print axioms RegularHeight.local_bound
#print axioms Strip.control
#print axioms Patch.mono
#print axioms Strip.patch
#print axioms Cell.patch_control

end DefinableGradient.Cover
