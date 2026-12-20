module

public import DefinableGradient.CoverFamilyTests
public import DefinableGradient.CoverFamilyCard
public import DefinableGradient.CoverSamples
public import DefinableGradient.CoverEnumerate
public import DefinableGradient.CoverRange

/-! # Generic uniform finiteness in every base dimension -/

@[expose] public section
noncomputable section
open Set Filter Topology WithLp
namespace DefinableGradient.Cover

open Generic Formula OMinimal Minimum
variable {m : ℕ} {S : OMinimal} {B : Point m → Set ℝ}

/-- Lemma 2.37 (pre:cover). The finite-range property in dimension one
follows directly from the one-variable clause of o-minimality. -/
theorem range_line {U : Set (Point 1)} (hd : S.DefSet U)
    (g : Point 1 → ℕ) (hg : ContinuousOn g U) : (g '' U).Finite := by
  classical
  obtain ⟨A,ha,hc,he⟩ := S.line ((S.defSet_pos one_pos _).mp hd)
  let D (I : Set ℝ) := (g ∘ singletonCoord) '' I
  have hfin (I : Set ℝ) (hi : I ∈ A) : (D I).Finite := by
    have hs : I ⊆ singletonCoord ⁻¹' U := by rw [← he]; exact subset_sUnion_of_mem hi
    have h1 : Continuous singletonCoord := by unfold singletonCoord; fun_prop
    have h2 : ContinuousOn (g ∘ singletonCoord) I := hg.comp h1.continuousOn hs
    exact ((hc I hi).isPreconnected.image _ h2).subsingleton.finite
  apply (ha.biUnion hfin).subset
  rintro _ ⟨z,hz,rfl⟩
  have h : singletonCoord (z 0) = z := by ext i; rw [Fin.fin_one_eq_zero i]; rfl
  have hmem : z 0 ∈ ⋃₀ A := by rw [he]; exact show singletonCoord (z 0) ∈ U by rwa [h]
  obtain ⟨I,hi,hz'⟩ := hmem
  exact mem_iUnion₂.mpr ⟨I,hi,z 0,hz',congrArg g h⟩

/-- Lemma 2.37 (pre:cover). Local constancy on a good open set gives
a uniform cardinal bound there by the finite-range property of the base. -/
theorem uniform_of_range (hm : 0 < m) (hd : ScalarFamily S B) (hf : ∀ x, (B x).Finite)
    (ih : ∀ D : Set (Point m), S.DefSet D → IsOpen D →
      ∀ g : Point m → ℕ, ContinuousOn g D → (g '' D).Finite) :
    ∃ (V : Set (Point m)) (N : ℕ), Good S univ V ∧ ∀ x ∈ V, (B x).ncard ≤ N := by
  obtain ⟨V,hv,hc⟩ := family_card hm hd hf (family_separated hm hd hf) (family_windows hm hd)
  let g (x) := (B x).ncard
  have hcont : ContinuousOn g V := by
    intro x hx
    have he : g =ᶠ[𝓝 x] fun _ ↦ g x := hc x hx
    exact ((continuousAt_const (y := g x)).congr he.symm).continuousWithinAt
  obtain ⟨N,hN⟩ := (ih V hv.defSet hv.op g hcont).bddAbove
  exact ⟨V,N,hv,fun x hx ↦ hN (mem_image_of_mem g hx)⟩

/-- Lemma 2.37 (pre:cover). Finite-range induction by vertical samples.
This is a statement about all continuous natural-valued maps on an open
definable set. The map itself need not be definable. -/
theorem range_open (S : OMinimal) (m : ℕ) :
    ∀ D : Set (Point m), S.DefSet D → IsOpen D →
      ∀ g : Point m → ℕ, ContinuousOn g D → (g '' D).Finite := by
  induction m with
  | zero =>
    intro D _ _ g _
    exact (Set.toFinite D).image g
  | succ m ih =>
    intro D hd ho g hg
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact range_line hd g hg
    obtain ⟨B,hB,hfin,_,hs⟩ := samples hm hd ho
    obtain ⟨W,N,hw,hN⟩ := uniform_of_range hm hB hfin ih
    obtain ⟨f,hf,hc⟩ := enumerate_fibers hm hB hfin N hN
    obtain ⟨V,hv,hV⟩ := good_finite isOpen_univ (show S.DefSet (univ : Set (Point m)) from
      Test.true_test S m) (P := fun i U ↦ ContinuousOn (f i) U)
      (fun i ↦ generic_continuous hm isOpen_univ (hf i)) (fun _ _ _ h hc ↦ hc.mono h)
    refine range_step hm hd ho (hv.inter hw) hf
      (fun i ↦ (hV i).mono inter_subset_left) ?_ ih g hg
    intro x hx t ht
    obtain ⟨y,hy,hit⟩ := hs x t ht
    obtain ⟨i,hi⟩ := hc x hx.2 y hy
    exact ⟨i,by rwa [hi]⟩

/-- Lemma 2.37 (pre:cover), finite fibers over a vector parameter have
uniformly bounded size off a definable set with empty interior. -/
theorem generic_uniform (hm : 0 < m) (hd : ScalarFamily S B) (hf : ∀ x, (B x).Finite) :
    ∃ (V : Set (Point m)) (N : ℕ), Good S univ V ∧ ∀ x ∈ V, (B x).ncard ≤ N :=
  uniform_of_range hm hd hf (range_open S m)

/-- Lemma 2.37 (pre:cover). A finite family of definable functions of
arbitrary finite regularity on a dense open set covers the finite fibers.
The functions are total, with no regularity required off the restriction. -/
theorem smooth_sheets (hm : 0 < m) (hd : ScalarFamily S B) (hf : ∀ x, (B x).Finite)
    (r : ℕ) :
    ∃ (V : Set (Point m)) (N : ℕ) (f : Fin N → Point m → ℝ), Good S univ V ∧
      (∀ i, S.DefScalar univ (f i)) ∧ (∀ i, ContDiffOn ℝ r (f i) V) ∧
      ∀ x ∈ V, ∀ t ∈ B x, ∃ i, f i x = t := by
  obtain ⟨W,N,hw,hN⟩ := generic_uniform hm hd hf
  obtain ⟨f,hf',hc⟩ := enumerate_fibers hm hd hf N hN
  have hu : S.DefSet (univ : Set (Point m)) := Test.true_test S m
  obtain ⟨V,hv,hV⟩ := good_finite isOpen_univ hu
    (P := fun i U ↦ ContDiffOn ℝ r (f i) U)
    (fun i ↦ scalar_smooth hm isOpen_univ hu (hf' i) r) (fun _ _ _ h hc ↦ hc.mono h)
  exact ⟨V ∩ W,N,f,hv.inter hw,hf',fun i ↦ (hV i).mono inter_subset_left,
    fun x hx ↦ hc x hx.2⟩

#print axioms range_line
#print axioms uniform_of_range
#print axioms range_open
#print axioms generic_uniform
#print axioms smooth_sheets

end DefinableGradient.Cover
