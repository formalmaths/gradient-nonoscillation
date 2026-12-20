module

public import DefinableGradient.BandCellsSign

/-! # Definability of the sign sets -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Levels.BandCells
open Matrix OMinimal Formula Minimum NormalChart

variable {S : OMinimal} {p m k n : ℕ+} {L : Set (Point p × Point m × ℝ)}
  {f : Point p × Point m × ℝ → Point n} {b : Point p × Point m × ℝ → Point k}

/-- Lemma 3.24 (lem:band-cells, eq:parameter-sign), test Pν directly,
including both the domain and the one-sided inequality. -/
theorem P_test (hkn : k.val ≤ n.val)
    (hf : S.DefSet ((fun z ↦ concatenate (external z) (f z)) '' L))
    (hb : ∀ z ∈ L, ∀ i, b z i = f z (Fin.castLE hkn i))
    (ν : Fin k) {d : ℕ} {t : Point d → Point p} {y : Point d → Point m}
    {E : Point d → ℝ} (hd : 0 < d) (ht : Tuple t) (hy : Tuple y) (hE : Term E) :
    Test S (fun i ↦ (t i, y i, E i) ∈ P L b ν) := by
  have h : Test S (fun i ↦ ∃ r : ℝ, ((t i,y i,E i) ∈ L ∧ r = b (t i,y i,E i) ν) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ioo (E i) (E i+δ), ∃ q : ℝ,
        ((t i,y i,x) ∈ L ∧ q = b (t i,y i,x) ν) ∧ r ≤ q) := by
    apply exists_real hd
    apply (coord_test hkn hf hb ν (Nat.succ_pos _) (ht.lift 1) (hy.lift 1)
      (hE.lift 1) (second d 1 0)).conj
    apply exists_real (Nat.succ_pos _)
    apply ((Formula.const 0).lt (second (d+1) 1 0) S).conj
    apply all_reals (Nat.succ_pos _)
    have hr := second d 1 0
    have hδ := second (d+1) 1 0
    have hx := second (d+1+1) 1 0
    have h₀ := ((hE.lift 1).lift 1).lift 1
    apply Formula.both ((h₀.lt hx S).conj (hx.lt (h₀.add (hδ.lift 1)) S))
    apply exists_real (Nat.succ_pos _)
    exact (coord_test hkn hf hb ν (Nat.succ_pos _) ((((ht.lift 1).lift 1).lift 1).lift 1)
      ((((hy.lift 1).lift 1).lift 1).lift 1) (hx.lift 1) (second (d+1+1+1) 1 0)).conj
        ((((hr.lift 1).lift 1).lift 1).le (second (d+1+1+1) 1 0) S)
  apply iff_test h
  intro i
  constructor
  · rintro ⟨_,⟨hz,rfl⟩,δ,hδ,hh⟩
    refine ⟨hz,δ,hδ,fun x hx ↦ ?_,fun x hx ↦ ?_⟩
    · obtain ⟨_,⟨hw,_⟩,_⟩ := hh x hx
      exact hw
    · obtain ⟨_,⟨_,rfl⟩,hw⟩ := hh x hx.1
      exact hw
  · rintro ⟨hz,δ,hδ,hsub,hh⟩
    exact ⟨_,⟨hz,rfl⟩,δ,hδ,fun x hx ↦ ⟨_,⟨hsub hx,rfl⟩,hh x ⟨hx,hsub hx⟩⟩⟩

/-- Lemma 3.24 (lem:band-cells, eq:parameter-sign), definability
in the original external coordinate order. -/
theorem P_def (hkn : k.val ≤ n.val)
    (hf : S.DefSet ((fun z ↦ concatenate (external z) (f z)) '' L))
    (hb : ∀ z ∈ L, ∀ i, b z i = f z (Fin.castLE hkn i))
    (ν : Fin k) : S.DefSet (external '' P L b ν) := by
  let d := m.val+1
  have h := second p.val d
  have hy : Tuple (fun i ↦ fstCoord m 1 (last p.val d i)) := fun j ↦ h (j.castAdd _)
  apply iff_test (P_test hkn hf hb ν (Nat.add_pos_left p.pos d) (first p.val d) hy
    (h ((0 : Fin 1).natAdd m.val)))
  intro x
  change unpackExt x ∈ P L b ν ↔ _
  constructor
  · exact fun hx ↦ ⟨_,hx,ext_read x⟩
  · rintro ⟨z,hz,rfl⟩
    rwa [read_ext]

#print axioms P_test
#print axioms P_def

end DefinableGradient.Levels.BandCells
