module

public import DefinableGradient.CapPairVolume
public import DefinableGradient.RowsCells

/-! # Smooth realizing pairs on one retained member -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Control
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Levels.Choice WithLp
variable (B : Sections)
local notation "μ" => B.C.m + 1
local notation "κ" => B.C.k.val
local notation "ℓ" => (Subtype.mk μ (Nat.succ_pos _) : ℕ+)
local notation "κ₂" => (Subtype.mk (κ + κ) (Nat.add_pos_left B.C.k.pos _) : ℕ+)

open FrameCalc
variable {r n : ℕ}

/-- Lemma 5.8 (lem:cap-controls, eq:cap-realizing-pairs). Choose the entire tuple and
pass to a retained smooth cell. At rank zero the tuple is empty. -/
theorem smooth_pairs {V : Set (Point μ)} (hv : V ∈ B.C.polarFamily)
    (hr : ∀ y ∈ V, Bornology.IsBounded (rows B y) ∧
      Module.finrank ℝ (Submodule.span ℝ (rows B y)) = r) :
    ∃ G ∈ B.C.polarFamily, IsOpen G ∧ G ⊆ V ∧
    ∃ p : Point μ → Point (r * (κ + κ)), (∀ y ∈ G, p y ∈ candidates B r y) ∧
      ∀ i : Fin r, B.C.S.DefMap G (fun y ↦ Rows.block (p y) i) ∧
        ContDiffOn ℝ 1 (fun y ↦ Rows.block (p y) i) G := by
  have hT := (polar_tests_original B.C).1
  have hn (y) (hy : y ∈ V) := candidates_nonempty B (hr y hy).1 (hr y hy).2
  rcases Nat.eq_zero_or_pos r with rfl | hr'
  · choose! p hp using hn
    exact ⟨_,hT.interior_mem hv,isOpen_interior,interior_subset,p,
      fun y hy ↦ hp y (interior_subset hy),fun i ↦ Fin.elim0 i⟩
  have hk : 0 < κ + κ := Nat.add_pos_left B.C.k.pos _
  have hd := Nat.mul_pos hr' hk
  obtain ⟨p,hp,hh⟩ := (candidates_def B hr').choice (Nat.succ_pos _) hd (hT.members _ hv).2 hn
  obtain ⟨G,hg,hs,hdef,ho,_,hc⟩ := Rows.smooth_cell hT hv hd hp
  refine ⟨G,hg,ho,hs,p,fun y hy ↦ hh y (hs hy),fun i ↦ ⟨?_,?_⟩⟩
  · exact Rows.block_map (Nat.succ_pos _) hk
      (B.C.S.defMap_subset (Nat.succ_pos _) hd hp hdef hs) i
  · apply contDiffOn_euclidean.mpr
    exact fun j ↦ (contDiffOn_euclidean.mp hc (finProdFinEquiv (i,j))).of_le (by norm_num)

/-- Lemma 5.8 (lem:cap-controls, eq:cap-pair-volume, eq:cap-realizing-pairs). Recover
the matrix on the common open set and the actual supremum comparison. -/
theorem realizing_pairs :
    ∃ r ≤ (μ), ∃ G ∈ B.C.polarFamily, IsOpen G ∧ G ⊆ B.O \ exceptional B ∧
    ∃ (A : Point μ → Matrix (Fin r) (Fin μ) ℝ) (γ : Fin r → Point μ → Point (κ + κ)),
      (∀ i, B.C.S.DefMap G (γ i) ∧ ContDiffOn ℝ 1 (γ i) G) ∧
      ∀ y ∈ G, Bornology.IsBounded (rows B y) ∧
        Module.finrank ℝ (Submodule.span ℝ (rows B y)) = r ∧
        A y ∈ Rows.tuples (rows B y) r ∧ 0 < sSup (Rows.volume '' Rows.tuples (rows B y) r) ∧
        sSup (Rows.volume '' Rows.tuples (rows B y) r) ≤ 2 * Rows.volume (A y) ∧
        ∀ i, realizes B y (γ i y) (toLp 2 (A y i)) := by
  obtain ⟨r,hr,V,hv,hs,h⟩ := rank_member B
  obtain ⟨G,hg,ho,ht,p,hp,hγ⟩ := smooth_pairs B hv h
  unfold candidates at hp
  simp only [mem_ofPred_eq] at hp
  choose! A ha hpos hmax using hp
  refine ⟨r,hr,G,hg,ho,ht.trans hs,A,fun i y ↦ Rows.block (p y) i,hγ,fun y hy ↦ ?_⟩
  have hm : A y ∈ Rows.tuples (rows B y) r := fun i ↦ ⟨_,ha y hy i⟩
  obtain ⟨hb,hr'⟩ := h y (ht hy)
  obtain ⟨h₁,h₂⟩ := (Rows.half_iff hb hm).mpr ⟨hpos y hy,hmax y hy⟩
  exact ⟨hb,hr',hm,h₁,h₂,ha y hy⟩

#print axioms smooth_pairs
#print axioms realizing_pairs

end DefinableGradient.Bands.Control
