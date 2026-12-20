module

public import DefinableGradient.CapPairData

/-! # Definable unscaled horizontal and projected gradients -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace DefinableGradient.Bands.Control
open Matrix OMinimal Formula Minimum NormalChart Time Blocks Visits Excursions

open Levels.Choice WithLp
variable (B : Sections) {n : ℕ}
  {y : Point n → Point (B.C.m + 1)} {x : Point n → Point (B.C.k.val + B.C.k.val)}

/-- Lemma 5.8 (lem:cap-controls, eq:cap-difference). Adjoin the norm of a tuple by its
nonnegative square root equation. -/
theorem with_norm {d : ℕ} {z : Point n → Point d} {P : Point n → ℝ → Prop}
    (hn : 0 < n) (hz : Tuple z)
    (h : Test B.C.S (fun i : Point (n+1) ↦ P (fstCoord n 1 i) (last n 1 i 0))) :
    Test B.C.S (fun i ↦ P i ‖z i‖) := by
  have ht : Test B.C.S (fun i ↦ ∃ r : ℝ, (0 ≤ r ∧ r^2 = ‖z i‖^2) ∧ P i r) := by
    apply exists_real hn
    exact (((Formula.const 0).le (second n 1 0) B.C.S).conj
      ((second n 1 0).sq.eq (hz.lift 1).sq B.C.S)).conj h
  apply iff_test ht
  intro i
  constructor
  · rintro ⟨r,⟨hr,he⟩,hp⟩
    rwa [← (sq_eq_sq₀ hr (norm_nonneg _)).mp he]
  · exact fun hp ↦ ⟨_,⟨norm_nonneg _,rfl⟩,hp⟩

/-- Lemma 5.8 (lem:cap-controls, eq:sphere-gradients). Evaluate the two unscaled blocks
of the polar gradient at an admissible direction. -/
theorem with_blocks {z : Point n → Point B.C.k}
    {P : Point n → Point (B.C.m + 1) → Point B.C.k → Prop}
    (hn : 0 < n) (hy : Tuple y) (hz : Tuple z)
    (h : ∀ {d : ℕ} (q : Point (n + d) → Point (B.C.m + 1)) (p : Point (n + d) → Point B.C.k),
      Tuple q → Tuple p → Test B.C.S (fun i ↦ P (fstCoord n d i) (q i) (p i))) :
    Test B.C.S (fun i ↦ z i ∈ B.dirs (y i) ∧ P i (B.L.q (y i,z i)) (B.L.p (y i,z i))) := by
  let m := B.C.m + 1
  let k := B.C.k.val
  let D := Atlas.ambient B.toCapData
  have hd : 0 < m + k := Nat.add_pos_right _ B.C.k.pos
  have ht : Test B.C.S (fun i ↦ ∃ g : Point (m+k),
      (concatenate (y i) (z i) ∈ Rows.packed D.D ∧
      g = gradient (D.H ∘ unpack m k) (concatenate (y i) (z i))) ∧
      ‖z i‖^2 = 1^2 ∧ P i (fstCoord m k g) (Polar.project (z i) (last m k g))) := by
    apply exists_point hn hd
    have hf : Tuple (fun i ↦ fstCoord m k (last n (m+k) i)) :=
      fun j ↦ second _ _ (j.castAdd k)
    have hl : Tuple (fun i ↦ last m k (last n (m+k) i)) :=
      fun j ↦ second _ _ (j.natAdd m)
    have hp : Tuple (fun i ↦ Polar.project (z (fstCoord n (m+k) i)) (last m k (last n (m+k) i))) :=
      hl.sub (fun j ↦ (ProfileJet.inner_term (hz.lift _) hl).mul (hz.lift _ j))
    exact (graph (energy_def D).2 (Nat.add_pos_left hn _) hd ((hy.cat hz).lift _) (second _ _)).conj
      (((hz.lift _).sq.eq (Formula.const (1^2)) B.C.S).conj
        (h _ _ hf hp))
  apply iff_test ht
  intro i
  have he : concatenate (y i) (z i) ∈ Rows.packed D.D ↔ (y i,z i) ∈ D.D := by
    change unpack m k (concatenate (y i) (z i)) ∈ D.D ↔ _
    rw [unpack_cat]
  simp only [he,sq_eq_sq₀ (norm_nonneg _) zero_le_one]
  constructor
  · rintro ⟨_,⟨hd',rfl⟩,hu,hp⟩
    have hs : (y i,z i) ∈ Polar.sphere B.C := ⟨hd',hu⟩
    obtain ⟨hq,hv⟩ := B.L.gradients _ hs
    obtain ⟨hf,hl⟩ := energy_split D hd'
    refine ⟨hs,?_⟩
    rw [hq,hv]
    exact (congrArg₂ (fun q p ↦ P i q (Polar.project (z i) p)) hf hl).mpr hp
  · rintro ⟨hs,hp⟩
    obtain ⟨hq,hv⟩ := B.L.gradients _ hs
    obtain ⟨hf,hl⟩ := energy_split D hs.1
    refine ⟨_,⟨hs.1,rfl⟩,hs.2,?_⟩
    rw [hq,hv] at hp
    exact (congrArg₂ (fun q p ↦ P i q (Polar.project (z i) p)) hf hl).mp hp

#print axioms with_norm
#print axioms with_blocks

end DefinableGradient.Bands.Control
